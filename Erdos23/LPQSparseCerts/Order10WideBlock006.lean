module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0288 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 843,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 2, 3, 3, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 0, 7, 7, 2, 7, 8, 9, 9, 2, 2, 0, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 9, 9, 0, 4, 4, 9, 7, 7, 9, 9, 5, 9, 0, 0, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 7, 8, 9, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0288_valid : lpqSparseCertificateCheck lpqOrder10Cert0288 = true := by
  decide +kernel

theorem lpqOrder10Cert0288_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0288 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0288_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0288.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0288 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0288 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0288 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0288 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0288 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0288 lpqOrder10Cert0288_semantic_valid) s

theorem lpqOrder10Cert0288_real_primal_bound (x : Fin lpqOrder10Cert0288.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0288 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0288 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0288 lpqOrder10Cert0288_valid x h

def lpqOrder10Cert0289 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 844,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 3, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 0, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 9, 9, 0, 4, 4, 9, 9, 7, 9, 9, 5, 9, 0, 0, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 7, 8, 9, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 5), (2, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0289_valid : lpqSparseCertificateCheck lpqOrder10Cert0289 = true := by
  decide +kernel

theorem lpqOrder10Cert0289_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0289 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0289_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0289.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0289 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0289 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0289 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0289 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0289 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0289 lpqOrder10Cert0289_semantic_valid) s

theorem lpqOrder10Cert0289_real_primal_bound (x : Fin lpqOrder10Cert0289.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0289 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0289 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0289 lpqOrder10Cert0289_valid x h

def lpqOrder10Cert0290 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 845,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 7, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0290_valid : lpqSparseCertificateCheck lpqOrder10Cert0290 = true := by
  decide +kernel

theorem lpqOrder10Cert0290_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0290 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0290_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0290.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0290 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0290 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0290 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0290 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0290 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0290 lpqOrder10Cert0290_semantic_valid) s

theorem lpqOrder10Cert0290_real_primal_bound (x : Fin lpqOrder10Cert0290.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0290 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0290 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0290 lpqOrder10Cert0290_valid x h

def lpqOrder10Cert0291 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 849,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 2, 7, 7, 7, 3, 8, 9, 9, 3, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 9, 8, 5, 9, 0, 0, 5, 9, 9, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0291_valid : lpqSparseCertificateCheck lpqOrder10Cert0291 = true := by
  decide +kernel

theorem lpqOrder10Cert0291_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0291 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0291_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0291.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0291 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0291 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0291 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0291 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0291 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0291 lpqOrder10Cert0291_semantic_valid) s

theorem lpqOrder10Cert0291_real_primal_bound (x : Fin lpqOrder10Cert0291.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0291 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0291 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0291 lpqOrder10Cert0291_valid x h

def lpqOrder10Cert0292 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 850,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 4, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 2, 7, 7, 7, 3, 8, 9, 9, 3, 3, 0, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 7, 9, 5, 9, 0, 0, 5, 9, 9, 9, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [(3, 5), (3, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0292_valid : lpqSparseCertificateCheck lpqOrder10Cert0292 = true := by
  decide +kernel

theorem lpqOrder10Cert0292_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0292 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0292_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0292.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0292 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0292 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0292 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0292 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0292 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0292 lpqOrder10Cert0292_semantic_valid) s

theorem lpqOrder10Cert0292_real_primal_bound (x : Fin lpqOrder10Cert0292.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0292 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0292 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0292 lpqOrder10Cert0292_valid x h

def lpqOrder10Cert0293 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 851,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 2, 7, 7, 7, 3, 8, 9, 9, 3, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0293_valid : lpqSparseCertificateCheck lpqOrder10Cert0293 = true := by
  decide +kernel

theorem lpqOrder10Cert0293_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0293 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0293_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0293.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0293 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0293 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0293 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0293 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0293 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0293 lpqOrder10Cert0293_semantic_valid) s

theorem lpqOrder10Cert0293_real_primal_bound (x : Fin lpqOrder10Cert0293.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0293 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0293 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0293 lpqOrder10Cert0293_valid x h

def lpqOrder10Cert0294 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 857,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 4, 4, 1, 1, 3, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 4, 4, 4, 0, 2, 3, 3, 1, 2, 2, 4, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 0, 7, 7, 7, 3, 8, 9, 9, 3, 3, 0, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 7, 7, 8, 5, 9, 0, 0, 5, 9, 9, 7, 7, 8, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 7, 8, 9, 9, 0, 0, 9],
  demands := [(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0294_valid : lpqSparseCertificateCheck lpqOrder10Cert0294 = true := by
  decide +kernel

theorem lpqOrder10Cert0294_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0294 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0294_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0294.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0294 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0294 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0294 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0294 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0294 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0294 lpqOrder10Cert0294_semantic_valid) s

theorem lpqOrder10Cert0294_real_primal_bound (x : Fin lpqOrder10Cert0294.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0294 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0294 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0294 lpqOrder10Cert0294_valid x h

def lpqOrder10Cert0295 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 858,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 4, 4, 2, 0, 4, 3, 1, 3, 2, 4, 2, 4, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 2, 0, 2, 1, 3, 1, 3, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 0, 7, 7, 2, 7, 9, 8, 9, 2, 0, 2, 7, 7, 7, 3, 8, 8, 9, 3, 0, 0, 8, 8, 9, 7, 4, 8, 9, 0, 4, 4, 8, 8, 7, 7, 8, 5, 9, 0, 5, 0, 9, 7, 9, 7, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 7, 7, 8, 8, 9, 0, 8, 0, 9, 7, 9, 7, 9, 8, 9, 0, 0, 9],
  demands := [(1, 6), (2, 5), (3, 4), (3, 5), (3, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0295_valid : lpqSparseCertificateCheck lpqOrder10Cert0295 = true := by
  decide +kernel

theorem lpqOrder10Cert0295_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0295 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0295_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0295.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0295 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0295 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0295 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0295 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0295 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0295 lpqOrder10Cert0295_semantic_valid) s

theorem lpqOrder10Cert0295_real_primal_bound (x : Fin lpqOrder10Cert0295.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0295 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0295 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0295 lpqOrder10Cert0295_valid x h

def lpqOrder10Cert0296 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 859,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 4, 4, 2, 0, 4, 3, 1, 3, 2, 2, 2, 4, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 2, 0, 2, 1, 1, 1, 3, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 9, 8, 9, 2, 0, 2, 7, 7, 7, 3, 8, 8, 9, 3, 0, 0, 8, 8, 9, 7, 4, 8, 9, 0, 4, 4, 8, 8, 7, 7, 8, 5, 9, 0, 5, 0, 9, 9, 9, 7, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 7, 7, 8, 8, 9, 0, 8, 0, 9, 9, 9, 7, 9, 8, 9, 0, 0, 9],
  demands := [(2, 5), (3, 4), (3, 5), (3, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0296_valid : lpqSparseCertificateCheck lpqOrder10Cert0296 = true := by
  decide +kernel

theorem lpqOrder10Cert0296_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0296 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0296_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0296.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0296 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0296 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0296 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0296 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0296 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0296 lpqOrder10Cert0296_semantic_valid) s

theorem lpqOrder10Cert0296_real_primal_bound (x : Fin lpqOrder10Cert0296.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0296 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0296 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0296 lpqOrder10Cert0296_valid x h

def lpqOrder10Cert0297 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 860,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 2, 4, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 4, 2, 0, 4, 3, 1, 3, 2, 4, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 2, 0, 2, 1, 3, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 0, 7, 7, 2, 7, 9, 8, 9, 2, 0, 2, 7, 7, 7, 3, 9, 8, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 9, 0, 4, 4, 8, 8, 7, 7, 8, 5, 9, 0, 5, 0, 9, 7, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 7, 7, 8, 8, 9, 0, 8, 0, 9, 7, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(1, 6), (2, 5), (3, 5), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0297_valid : lpqSparseCertificateCheck lpqOrder10Cert0297 = true := by
  decide +kernel

theorem lpqOrder10Cert0297_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0297 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0297_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0297.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0297 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0297 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0297 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0297 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0297 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0297 lpqOrder10Cert0297_semantic_valid) s

theorem lpqOrder10Cert0297_real_primal_bound (x : Fin lpqOrder10Cert0297.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0297 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0297 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0297 lpqOrder10Cert0297_valid x h

def lpqOrder10Cert0298 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 861,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 2, 4, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 4, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 9, 8, 9, 2, 0, 2, 7, 7, 7, 3, 9, 8, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 9, 0, 4, 4, 8, 8, 7, 7, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 7, 7, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(2, 5), (3, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0298_valid : lpqSparseCertificateCheck lpqOrder10Cert0298 = true := by
  decide +kernel

theorem lpqOrder10Cert0298_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0298 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0298_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0298.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0298 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0298 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0298 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0298 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0298 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0298 lpqOrder10Cert0298_semantic_valid) s

theorem lpqOrder10Cert0298_real_primal_bound (x : Fin lpqOrder10Cert0298.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0298 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0298 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0298 lpqOrder10Cert0298_valid x h

def lpqOrder10Cert0299 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 862,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 4, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 2, 7, 1, 7, 7, 8, 8, 9, 1, 1, 2, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 9, 0, 4, 4, 8, 8, 9, 9, 8, 5, 9, 0, 5, 5, 7, 7, 9, 9, 9, 9, 6, 2, 4, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 2, 8, 8, 7, 7, 8, 8, 9, 0, 8, 4, 7, 7, 9, 9, 9, 9, 9, 2, 4, 9],
  demands := [(0, 6), (1, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0299_valid : lpqSparseCertificateCheck lpqOrder10Cert0299 = true := by
  decide +kernel

theorem lpqOrder10Cert0299_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0299 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0299_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0299.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0299 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0299 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0299 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0299 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0299 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0299 lpqOrder10Cert0299_semantic_valid) s

theorem lpqOrder10Cert0299_real_primal_bound (x : Fin lpqOrder10Cert0299.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0299 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0299 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0299 lpqOrder10Cert0299_valid x h

def lpqOrder10Cert0300 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 863,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 0, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 9, 0, 4, 4, 8, 8, 9, 9, 8, 5, 9, 0, 5, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 7, 7, 8, 8, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0300_valid : lpqSparseCertificateCheck lpqOrder10Cert0300 = true := by
  decide +kernel

theorem lpqOrder10Cert0300_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0300 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0300_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0300.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0300 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0300 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0300 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0300 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0300 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0300 lpqOrder10Cert0300_semantic_valid) s

theorem lpqOrder10Cert0300_real_primal_bound (x : Fin lpqOrder10Cert0300.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0300 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0300 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0300 lpqOrder10Cert0300_valid x h

def lpqOrder10Cert0301 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 864,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 9, 0, 4, 4, 8, 8, 9, 9, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 7, 7, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0301_valid : lpqSparseCertificateCheck lpqOrder10Cert0301 = true := by
  decide +kernel

theorem lpqOrder10Cert0301_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0301 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0301_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0301.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0301 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0301 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0301 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0301 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0301 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0301 lpqOrder10Cert0301_semantic_valid) s

theorem lpqOrder10Cert0301_real_primal_bound (x : Fin lpqOrder10Cert0301.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0301 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0301 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0301 lpqOrder10Cert0301_valid x h

def lpqOrder10Cert0302 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 869,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 4, 4, 1, 1, 3, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 2, 7, 7, 7, 3, 8, 9, 9, 3, 3, 0, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 7, 8, 5, 9, 0, 0, 5, 9, 9, 9, 7, 8, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 7, 8, 9, 9, 0, 0, 9],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0302_valid : lpqSparseCertificateCheck lpqOrder10Cert0302 = true := by
  decide +kernel

theorem lpqOrder10Cert0302_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0302 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0302_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0302.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0302 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0302 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0302 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0302 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0302 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0302 lpqOrder10Cert0302_semantic_valid) s

theorem lpqOrder10Cert0302_real_primal_bound (x : Fin lpqOrder10Cert0302.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0302 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0302 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0302 lpqOrder10Cert0302_valid x h

def lpqOrder10Cert0303 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 870,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 4, 3, 1, 3, 2, 2, 2, 4, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 1, 1, 3, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 2, 7, 7, 7, 3, 8, 8, 9, 3, 0, 0, 8, 8, 8, 7, 4, 8, 9, 0, 4, 4, 8, 8, 8, 7, 8, 5, 9, 0, 5, 0, 9, 9, 9, 7, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 9, 9, 7, 9, 8, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0303_valid : lpqSparseCertificateCheck lpqOrder10Cert0303 = true := by
  decide +kernel

theorem lpqOrder10Cert0303_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0303 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0303_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0303.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0303 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0303 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0303 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0303 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0303 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0303 lpqOrder10Cert0303_semantic_valid) s

theorem lpqOrder10Cert0303_real_primal_bound (x : Fin lpqOrder10Cert0303.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0303 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0303 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0303 lpqOrder10Cert0303_valid x h

def lpqOrder10Cert0304 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 871,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 4, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 4, 3, 1, 3, 2, 2, 4, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 1, 3, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 0, 7, 7, 7, 3, 9, 8, 9, 3, 0, 3, 8, 8, 8, 9, 4, 8, 9, 0, 4, 4, 8, 8, 8, 7, 8, 5, 9, 0, 5, 0, 9, 9, 7, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 9, 7, 9, 9, 8, 9, 0, 0, 9],
  demands := [(2, 6), (3, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0304_valid : lpqSparseCertificateCheck lpqOrder10Cert0304 = true := by
  decide +kernel

theorem lpqOrder10Cert0304_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0304 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0304_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0304.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0304 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0304 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0304 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0304 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0304 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0304 lpqOrder10Cert0304_semantic_valid) s

theorem lpqOrder10Cert0304_real_primal_bound (x : Fin lpqOrder10Cert0304.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0304 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0304 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0304 lpqOrder10Cert0304_valid x h

def lpqOrder10Cert0305 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 872,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 4, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 2, 7, 7, 7, 3, 9, 8, 9, 3, 0, 3, 8, 8, 8, 9, 4, 8, 9, 0, 4, 4, 8, 8, 8, 7, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(3, 5), (5, 6)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0305_valid : lpqSparseCertificateCheck lpqOrder10Cert0305 = true := by
  decide +kernel

theorem lpqOrder10Cert0305_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0305 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0305_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0305.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0305 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0305 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0305 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0305 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0305 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0305 lpqOrder10Cert0305_semantic_valid) s

theorem lpqOrder10Cert0305_real_primal_bound (x : Fin lpqOrder10Cert0305.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0305 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0305 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0305 lpqOrder10Cert0305_valid x h

def lpqOrder10Cert0306 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 873,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 2, 3, 1, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 2, 7, 7, 7, 3, 8, 8, 9, 3, 0, 0, 8, 8, 8, 7, 4, 8, 9, 0, 4, 4, 8, 8, 8, 7, 8, 5, 9, 0, 5, 5, 9, 9, 9, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 9, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0306_valid : lpqSparseCertificateCheck lpqOrder10Cert0306 = true := by
  decide +kernel

theorem lpqOrder10Cert0306_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0306 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0306_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0306.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0306 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0306 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0306 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0306 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0306 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0306 lpqOrder10Cert0306_semantic_valid) s

theorem lpqOrder10Cert0306_real_primal_bound (x : Fin lpqOrder10Cert0306.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0306 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0306 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0306 lpqOrder10Cert0306_valid x h

def lpqOrder10Cert0307 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 874,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 0, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 8, 9, 0, 4, 4, 8, 8, 8, 9, 8, 5, 9, 0, 5, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0307_valid : lpqSparseCertificateCheck lpqOrder10Cert0307 = true := by
  decide +kernel

theorem lpqOrder10Cert0307_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0307 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0307_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0307.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0307 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0307 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0307 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0307 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0307 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0307 lpqOrder10Cert0307_semantic_valid) s

theorem lpqOrder10Cert0307_real_primal_bound (x : Fin lpqOrder10Cert0307.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0307 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0307 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0307 lpqOrder10Cert0307_valid x h

def lpqOrder10Cert0308 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 875,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 8, 9, 0, 4, 4, 8, 8, 8, 9, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0308_valid : lpqSparseCertificateCheck lpqOrder10Cert0308 = true := by
  decide +kernel

theorem lpqOrder10Cert0308_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0308 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0308_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0308.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0308 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0308 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0308 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0308 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0308 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0308 lpqOrder10Cert0308_semantic_valid) s

theorem lpqOrder10Cert0308_real_primal_bound (x : Fin lpqOrder10Cert0308.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0308 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0308 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0308 lpqOrder10Cert0308_valid x h

def lpqOrder10Cert0309 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 877,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 2, 7, 7, 7, 3, 8, 8, 9, 3, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0309_valid : lpqSparseCertificateCheck lpqOrder10Cert0309 = true := by
  decide +kernel

theorem lpqOrder10Cert0309_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0309 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0309_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0309.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0309 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0309 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0309 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0309 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0309 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0309 lpqOrder10Cert0309_semantic_valid) s

theorem lpqOrder10Cert0309_real_primal_bound (x : Fin lpqOrder10Cert0309.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0309 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0309 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0309 lpqOrder10Cert0309_valid x h

def lpqOrder10Cert0310 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 878,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 2, 7, 7, 7, 3, 8, 8, 9, 3, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0310_valid : lpqSparseCertificateCheck lpqOrder10Cert0310 = true := by
  decide +kernel

theorem lpqOrder10Cert0310_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0310 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0310_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0310.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0310 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0310 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0310 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0310 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0310 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0310 lpqOrder10Cert0310_semantic_valid) s

theorem lpqOrder10Cert0310_real_primal_bound (x : Fin lpqOrder10Cert0310.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0310 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0310 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0310 lpqOrder10Cert0310_valid x h

def lpqOrder10Cert0311 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 879,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 4, 4, 4, 1, 1, 3, 2, 2, 2, 0, 4, 4, 4, 1, 1, 3, 2, 4, 4, 4, 0, 2, 2, 3, 3, 1, 2, 4, 4, 4, 2, 0, 2, 3, 3, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 9, 0, 0, 0, 7, 1, 7, 7, 9, 9, 9, 1, 1, 0, 7, 7, 2, 7, 9, 9, 9, 2, 2, 0, 7, 7, 7, 3, 9, 9, 9, 3, 3, 0, 9, 7, 7, 7, 4, 9, 9, 0, 0, 4, 9, 7, 7, 7, 9, 5, 9, 0, 0, 5, 9, 7, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0311_valid : lpqSparseCertificateCheck lpqOrder10Cert0311 = true := by
  decide +kernel

theorem lpqOrder10Cert0311_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0311 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0311_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0311.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0311 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0311 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0311 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0311 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0311 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0311 lpqOrder10Cert0311_semantic_valid) s

theorem lpqOrder10Cert0311_real_primal_bound (x : Fin lpqOrder10Cert0311.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0311 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0311 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0311 lpqOrder10Cert0311_valid x h

def lpqOrder10Cert0312 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 880,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 4, 2, 2, 1, 3, 1, 2, 2, 2, 4, 0, 4, 4, 3, 1, 3, 2, 4, 4, 2, 4, 0, 2, 3, 3, 1, 2, 4, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 1, 3, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 0, 7, 7, 2, 7, 8, 9, 9, 2, 2, 0, 7, 7, 7, 3, 8, 9, 9, 3, 0, 3, 8, 8, 8, 7, 4, 9, 9, 0, 4, 0, 9, 7, 7, 9, 8, 5, 9, 0, 0, 5, 9, 7, 7, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 7, 8, 9, 9, 0, 8, 0, 9, 7, 7, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6), (3, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(308, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0312_valid : lpqSparseCertificateCheck lpqOrder10Cert0312 = true := by
  decide +kernel

theorem lpqOrder10Cert0312_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0312 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0312_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0312.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0312 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0312 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0312 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0312 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0312 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0312 lpqOrder10Cert0312_semantic_valid) s

theorem lpqOrder10Cert0312_real_primal_bound (x : Fin lpqOrder10Cert0312.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0312 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0312 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0312 lpqOrder10Cert0312_valid x h

def lpqOrder10Cert0313 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 881,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 4, 4, 2, 2, 0, 2, 3, 3, 1, 4, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 3, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 3, 7, 1, 7, 7, 8, 9, 9, 1, 1, 3, 7, 7, 2, 7, 8, 9, 9, 2, 2, 3, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 9, 9, 0, 4, 4, 7, 7, 7, 9, 9, 5, 9, 3, 4, 5, 7, 7, 7, 9, 9, 9, 6, 3, 4, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 3, 8, 8, 8, 7, 8, 9, 9, 0, 8, 4, 7, 7, 7, 9, 9, 9, 9, 3, 4, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0313_valid : lpqSparseCertificateCheck lpqOrder10Cert0313 = true := by
  decide +kernel

theorem lpqOrder10Cert0313_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0313 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0313_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0313.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0313 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0313 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0313 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0313 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0313 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0313 lpqOrder10Cert0313_semantic_valid) s

theorem lpqOrder10Cert0313_real_primal_bound (x : Fin lpqOrder10Cert0313.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0313 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0313 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0313 lpqOrder10Cert0313_valid x h

def lpqOrder10Cert0314 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 882,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 4, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 4, 2, 0, 2, 3, 3, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 0, 7, 7, 2, 7, 8, 9, 9, 2, 2, 0, 7, 7, 7, 3, 8, 9, 9, 3, 3, 0, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 7, 7, 7, 9, 5, 9, 0, 0, 5, 9, 7, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 7, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0314_valid : lpqSparseCertificateCheck lpqOrder10Cert0314 = true := by
  decide +kernel

theorem lpqOrder10Cert0314_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0314 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0314_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0314.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0314 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0314 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0314 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0314 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0314 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0314 lpqOrder10Cert0314_semantic_valid) s

theorem lpqOrder10Cert0314_real_primal_bound (x : Fin lpqOrder10Cert0314.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0314 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0314 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0314 lpqOrder10Cert0314_valid x h

def lpqOrder10Cert0315 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 883,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 2, 4, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 4, 2, 0, 4, 3, 1, 3, 4, 4, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 3, 2, 0, 2, 3, 3, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 2, 7, 1, 7, 7, 8, 8, 9, 1, 1, 2, 7, 7, 2, 7, 9, 8, 9, 2, 0, 2, 7, 7, 7, 3, 9, 8, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 9, 0, 4, 4, 8, 8, 7, 7, 8, 5, 9, 0, 5, 4, 7, 7, 9, 9, 9, 8, 6, 2, 4, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 2, 8, 8, 7, 7, 8, 8, 9, 0, 8, 4, 7, 7, 9, 9, 9, 8, 9, 2, 4, 9],
  demands := [(0, 6), (1, 6), (2, 5), (3, 5), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0315_valid : lpqSparseCertificateCheck lpqOrder10Cert0315 = true := by
  decide +kernel

theorem lpqOrder10Cert0315_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0315 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0315_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0315.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0315 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0315 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0315 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0315 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0315 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0315 lpqOrder10Cert0315_semantic_valid) s

theorem lpqOrder10Cert0315_real_primal_bound (x : Fin lpqOrder10Cert0315.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0315 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0315 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0315 lpqOrder10Cert0315_valid x h

def lpqOrder10Cert0316 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 884,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 2, 3, 1, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 0, 7, 7, 2, 7, 8, 8, 9, 2, 2, 0, 7, 7, 7, 3, 8, 8, 9, 3, 0, 0, 8, 8, 8, 7, 4, 8, 9, 0, 4, 4, 8, 8, 8, 7, 8, 5, 9, 0, 5, 5, 9, 7, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 7, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(1, 6), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (36, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0316_valid : lpqSparseCertificateCheck lpqOrder10Cert0316 = true := by
  decide +kernel

theorem lpqOrder10Cert0316_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0316 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0316_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0316.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0316 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0316 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0316 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0316 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0316 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0316 lpqOrder10Cert0316_semantic_valid) s

theorem lpqOrder10Cert0316_real_primal_bound (x : Fin lpqOrder10Cert0316.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0316 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0316 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0316 lpqOrder10Cert0316_valid x h

def lpqOrder10Cert0317 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 885,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 4, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 3, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 3, 7, 1, 7, 7, 8, 8, 9, 1, 1, 3, 7, 7, 2, 7, 8, 8, 9, 2, 2, 3, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 8, 9, 0, 4, 4, 8, 8, 8, 9, 8, 5, 9, 0, 5, 5, 7, 7, 7, 9, 9, 9, 6, 3, 4, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 3, 8, 8, 8, 7, 8, 8, 9, 0, 8, 4, 7, 7, 7, 9, 9, 9, 9, 3, 4, 9],
  demands := [(0, 6), (1, 6), (2, 6)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0317_valid : lpqSparseCertificateCheck lpqOrder10Cert0317 = true := by
  decide +kernel

theorem lpqOrder10Cert0317_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0317 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0317_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0317.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0317 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0317 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0317 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0317 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0317 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0317 lpqOrder10Cert0317_semantic_valid) s

theorem lpqOrder10Cert0317_real_primal_bound (x : Fin lpqOrder10Cert0317.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0317 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0317 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0317 lpqOrder10Cert0317_valid x h

def lpqOrder10Cert0318 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 886,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 0, 7, 7, 2, 7, 8, 8, 9, 2, 2, 0, 7, 7, 7, 3, 8, 8, 9, 3, 3, 0, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 7, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 7, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(1, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0318_valid : lpqSparseCertificateCheck lpqOrder10Cert0318 = true := by
  decide +kernel

theorem lpqOrder10Cert0318_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0318 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0318_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0318.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0318 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0318 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0318 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0318 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0318 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0318 lpqOrder10Cert0318_semantic_valid) s

theorem lpqOrder10Cert0318_real_primal_bound (x : Fin lpqOrder10Cert0318.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0318 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0318 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0318 lpqOrder10Cert0318_valid x h

def lpqOrder10Cert0319 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 887,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 3, 3, 3, 1, 1, 1, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 1, 7, 1, 7, 7, 9, 9, 9, 1, 0, 1, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 9, 9, 9, 4, 8, 8, 0, 4, 4, 8, 9, 9, 9, 8, 5, 8, 0, 5, 5, 8, 9, 9, 9, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 1, 8, 7, 7, 7, 8, 8, 8, 0, 8, 4, 7, 9, 9, 9, 9, 9, 9, 1, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0319_valid : lpqSparseCertificateCheck lpqOrder10Cert0319 = true := by
  decide +kernel

theorem lpqOrder10Cert0319_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0319 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0319_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0319.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0319 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0319 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0319 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0319 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0319 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0319 lpqOrder10Cert0319_semantic_valid) s

theorem lpqOrder10Cert0319_real_primal_bound (x : Fin lpqOrder10Cert0319.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0319 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0319 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0319 lpqOrder10Cert0319_valid x h

def lpqOrder10Cert0320 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 888,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 3, 3, 3, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 9, 9, 9, 1, 0, 1, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 9, 9, 9, 4, 8, 8, 0, 4, 4, 8, 9, 9, 9, 8, 5, 8, 0, 5, 5, 8, 9, 9, 9, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 7, 7, 7, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0320_valid : lpqSparseCertificateCheck lpqOrder10Cert0320 = true := by
  decide +kernel

theorem lpqOrder10Cert0320_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0320 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0320_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0320.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0320 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0320 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0320 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0320 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0320 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0320 lpqOrder10Cert0320_semantic_valid) s

theorem lpqOrder10Cert0320_real_primal_bound (x : Fin lpqOrder10Cert0320.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0320 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0320 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0320 lpqOrder10Cert0320_valid x h

def lpqOrder10Cert0321 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 889,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 4, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 4, 2, 0, 2, 3, 3, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 0, 7, 7, 7, 3, 8, 9, 9, 3, 3, 0, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 7, 7, 9, 5, 9, 0, 0, 5, 9, 9, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(2, 5), (2, 6), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0321_valid : lpqSparseCertificateCheck lpqOrder10Cert0321 = true := by
  decide +kernel

theorem lpqOrder10Cert0321_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0321 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0321_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0321.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0321 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0321 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0321 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0321 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0321 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0321 lpqOrder10Cert0321_semantic_valid) s

theorem lpqOrder10Cert0321_real_primal_bound (x : Fin lpqOrder10Cert0321.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0321 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0321 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0321 lpqOrder10Cert0321_valid x h

def lpqOrder10Cert0322 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 890,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 2, 3, 1, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 0, 7, 7, 7, 3, 8, 8, 9, 3, 0, 0, 8, 8, 8, 7, 4, 8, 9, 0, 4, 4, 8, 8, 8, 7, 8, 5, 9, 0, 5, 5, 9, 9, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 9, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0322_valid : lpqSparseCertificateCheck lpqOrder10Cert0322 = true := by
  decide +kernel

theorem lpqOrder10Cert0322_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0322 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0322_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0322.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0322 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0322 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0322 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0322 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0322 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0322 lpqOrder10Cert0322_semantic_valid) s

theorem lpqOrder10Cert0322_real_primal_bound (x : Fin lpqOrder10Cert0322.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0322 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0322 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0322 lpqOrder10Cert0322_valid x h

def lpqOrder10Cert0323 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 891,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 0, 7, 7, 2, 7, 8, 8, 9, 2, 2, 0, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 8, 9, 0, 4, 4, 8, 8, 8, 9, 8, 5, 9, 0, 5, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 7, 8, 8, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 6), (2, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0323_valid : lpqSparseCertificateCheck lpqOrder10Cert0323 = true := by
  decide +kernel

theorem lpqOrder10Cert0323_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0323 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0323_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0323.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0323 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0323 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0323 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0323 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0323 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0323 lpqOrder10Cert0323_semantic_valid) s

theorem lpqOrder10Cert0323_real_primal_bound (x : Fin lpqOrder10Cert0323.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0323 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0323 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0323 lpqOrder10Cert0323_valid x h

def lpqOrder10Cert0324 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 892,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 0, 7, 7, 7, 3, 8, 8, 9, 3, 3, 0, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(2, 6), (3, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0324_valid : lpqSparseCertificateCheck lpqOrder10Cert0324 = true := by
  decide +kernel

theorem lpqOrder10Cert0324_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0324 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0324_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0324.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0324 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0324 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0324 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0324 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0324 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0324 lpqOrder10Cert0324_semantic_valid) s

theorem lpqOrder10Cert0324_real_primal_bound (x : Fin lpqOrder10Cert0324.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0324 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0324 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0324 lpqOrder10Cert0324_valid x h

def lpqOrder10Cert0325 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 893,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 4, 4, 4, 1, 3, 3, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 4, 4, 0, 2, 2, 3, 1, 1, 2, 2, 4, 4, 2, 0, 2, 3, 1, 1, 2, 2, 4, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 1, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 1, 7, 7, 2, 7, 8, 8, 8, 2, 0, 0, 7, 7, 7, 3, 8, 8, 8, 3, 0, 0, 8, 8, 7, 7, 4, 8, 8, 0, 4, 4, 8, 8, 7, 7, 8, 5, 8, 0, 5, 5, 8, 8, 7, 7, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 7, 7, 8, 8, 8, 0, 8, 0, 9, 9, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0325_valid : lpqSparseCertificateCheck lpqOrder10Cert0325 = true := by
  decide +kernel

theorem lpqOrder10Cert0325_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0325 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0325_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0325.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0325 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0325 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0325 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0325 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0325 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0325 lpqOrder10Cert0325_semantic_valid) s

theorem lpqOrder10Cert0325_real_primal_bound (x : Fin lpqOrder10Cert0325.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0325 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0325 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0325 lpqOrder10Cert0325_valid x h

def lpqOrder10Cert0326 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 894,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 2, 3, 1, 1, 2, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 1, 2, 0, 2, 1, 3, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 0, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 8, 8, 8, 3, 0, 0, 8, 8, 9, 7, 4, 8, 8, 0, 4, 4, 8, 8, 9, 7, 8, 5, 8, 0, 5, 5, 8, 8, 9, 7, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 7, 7, 8, 8, 8, 0, 8, 0, 9, 7, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0326_valid : lpqSparseCertificateCheck lpqOrder10Cert0326 = true := by
  decide +kernel

theorem lpqOrder10Cert0326_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0326 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0326_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0326.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0326 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0326 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0326 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0326 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0326 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0326 lpqOrder10Cert0326_semantic_valid) s

theorem lpqOrder10Cert0326_real_primal_bound (x : Fin lpqOrder10Cert0326.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0326 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0326 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0326 lpqOrder10Cert0326_valid x h

def lpqOrder10Cert0327 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 895,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 2, 3, 1, 1, 2, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 1, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 1, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 8, 8, 8, 3, 0, 0, 8, 8, 9, 7, 4, 8, 8, 0, 4, 4, 8, 8, 9, 7, 8, 5, 8, 0, 5, 5, 8, 8, 9, 7, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 7, 7, 8, 8, 8, 0, 8, 0, 9, 9, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0327_valid : lpqSparseCertificateCheck lpqOrder10Cert0327 = true := by
  decide +kernel

theorem lpqOrder10Cert0327_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0327 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0327_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0327.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0327 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0327 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0327 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0327 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0327 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0327 lpqOrder10Cert0327_semantic_valid) s

theorem lpqOrder10Cert0327_real_primal_bound (x : Fin lpqOrder10Cert0327.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0327 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0327 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0327 lpqOrder10Cert0327_valid x h

def lpqOrder10Cert0328 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 896,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 1, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 2, 7, 1, 7, 7, 8, 8, 8, 1, 1, 2, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 8, 0, 4, 4, 8, 8, 9, 9, 8, 5, 8, 0, 5, 5, 8, 8, 9, 9, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 2, 8, 8, 7, 7, 8, 8, 8, 0, 8, 4, 7, 7, 9, 9, 9, 9, 9, 2, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0328_valid : lpqSparseCertificateCheck lpqOrder10Cert0328 = true := by
  decide +kernel

theorem lpqOrder10Cert0328_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0328 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0328_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0328.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0328 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0328 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0328 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0328 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0328 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0328 lpqOrder10Cert0328_semantic_valid) s

theorem lpqOrder10Cert0328_real_primal_bound (x : Fin lpqOrder10Cert0328.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0328 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0328 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0328 lpqOrder10Cert0328_valid x h

def lpqOrder10Cert0329 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 897,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 1, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 0, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 8, 0, 4, 4, 8, 8, 9, 9, 8, 5, 8, 0, 5, 5, 8, 8, 9, 9, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 7, 7, 8, 8, 8, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0329_valid : lpqSparseCertificateCheck lpqOrder10Cert0329 = true := by
  decide +kernel

theorem lpqOrder10Cert0329_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0329 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0329_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0329.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0329 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0329 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0329 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0329 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0329 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0329 lpqOrder10Cert0329_semantic_valid) s

theorem lpqOrder10Cert0329_real_primal_bound (x : Fin lpqOrder10Cert0329.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0329 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0329 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0329 lpqOrder10Cert0329_valid x h

def lpqOrder10Cert0330 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 898,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 3, 3, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 1, 7, 7, 2, 7, 9, 9, 9, 2, 0, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 9, 9, 4, 8, 8, 0, 4, 4, 8, 8, 9, 9, 8, 5, 8, 0, 5, 5, 8, 8, 9, 9, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 7, 7, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0330_valid : lpqSparseCertificateCheck lpqOrder10Cert0330 = true := by
  decide +kernel

theorem lpqOrder10Cert0330_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0330 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0330_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0330.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0330 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0330 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0330 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0330 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0330 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0330 lpqOrder10Cert0330_semantic_valid) s

theorem lpqOrder10Cert0330_real_primal_bound (x : Fin lpqOrder10Cert0330.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0330 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0330 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0330 lpqOrder10Cert0330_valid x h

def lpqOrder10Cert0331 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 899,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 9, 0, 0, 0, 7, 1, 7, 7, 8, 8, 9, 1, 1, 1, 7, 7, 2, 7, 8, 8, 9, 2, 2, 2, 7, 7, 7, 3, 8, 8, 9, 3, 3, 0, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [(3, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0331_valid : lpqSparseCertificateCheck lpqOrder10Cert0331 = true := by
  decide +kernel

theorem lpqOrder10Cert0331_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0331 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0331_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0331.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0331 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0331 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0331 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0331 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0331 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0331 lpqOrder10Cert0331_semantic_valid) s

theorem lpqOrder10Cert0331_real_primal_bound (x : Fin lpqOrder10Cert0331.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0331 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0331 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0331 lpqOrder10Cert0331_valid x h

def lpqOrder10Cert0332 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 900,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 2, 2, 3, 1, 1, 2, 2, 2, 4, 2, 0, 2, 3, 1, 1, 2, 2, 2, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 1, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 1, 7, 7, 2, 7, 8, 8, 8, 2, 2, 2, 7, 7, 7, 3, 8, 8, 8, 3, 0, 0, 8, 8, 8, 7, 4, 8, 8, 0, 4, 4, 8, 8, 8, 7, 8, 5, 8, 0, 5, 5, 8, 8, 8, 7, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 8, 7, 8, 8, 8, 0, 8, 0, 9, 9, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0332_valid : lpqSparseCertificateCheck lpqOrder10Cert0332 = true := by
  decide +kernel

theorem lpqOrder10Cert0332_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0332 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0332_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0332.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0332 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0332 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0332 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0332 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0332 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0332 lpqOrder10Cert0332_semantic_valid) s

theorem lpqOrder10Cert0332_real_primal_bound (x : Fin lpqOrder10Cert0332.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0332 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0332 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0332 lpqOrder10Cert0332_valid x h

def lpqOrder10Cert0333 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 901,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 1, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 1, 7, 7, 2, 7, 8, 8, 8, 2, 2, 0, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 8, 8, 0, 4, 4, 8, 8, 8, 9, 8, 5, 8, 0, 5, 5, 8, 8, 8, 9, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 8, 7, 8, 8, 8, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0333_valid : lpqSparseCertificateCheck lpqOrder10Cert0333 = true := by
  decide +kernel

theorem lpqOrder10Cert0333_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0333 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0333_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0333.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0333 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0333 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0333 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0333 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0333 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0333 lpqOrder10Cert0333_semantic_valid) s

theorem lpqOrder10Cert0333_real_primal_bound (x : Fin lpqOrder10Cert0333.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0333 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0333 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0333 lpqOrder10Cert0333_valid x h

def lpqOrder10Cert0334 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 902,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 1, 7, 7, 2, 7, 8, 8, 8, 2, 2, 2, 7, 7, 7, 3, 9, 9, 9, 3, 0, 3, 8, 8, 8, 9, 4, 8, 8, 0, 4, 4, 8, 8, 8, 9, 8, 5, 8, 0, 5, 5, 8, 8, 8, 9, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 8, 7, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0334_valid : lpqSparseCertificateCheck lpqOrder10Cert0334 = true := by
  decide +kernel

theorem lpqOrder10Cert0334_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0334 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0334_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0334.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0334 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0334 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0334 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0334 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0334 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0334 lpqOrder10Cert0334_semantic_valid) s

theorem lpqOrder10Cert0334_real_primal_bound (x : Fin lpqOrder10Cert0334.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0334 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0334 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0334 lpqOrder10Cert0334_valid x h

def lpqOrder10Cert0335 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 903,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 8, 8, 0, 0, 0, 7, 1, 7, 7, 8, 8, 8, 1, 1, 1, 7, 7, 2, 7, 8, 8, 8, 2, 2, 2, 7, 7, 7, 3, 8, 8, 8, 3, 3, 3, 8, 8, 8, 8, 4, 8, 8, 0, 4, 4, 8, 8, 8, 8, 8, 5, 8, 0, 5, 5, 8, 8, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 8, 8, 8, 7, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0335_valid : lpqSparseCertificateCheck lpqOrder10Cert0335 = true := by
  decide +kernel

theorem lpqOrder10Cert0335_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0335 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0335_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0335.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0335 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0335 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0335 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0335 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0335 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0335 lpqOrder10Cert0335_semantic_valid) s

theorem lpqOrder10Cert0335_real_primal_bound (x : Fin lpqOrder10Cert0335.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0335 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0335 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0335 lpqOrder10Cert0335_valid x h

end Erdos23
