module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0528 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1608,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 1, 3, 0, 9, 9, 9, 8, 4, 9, 0, 1, 0, 4, 9, 9, 9, 8, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 9, 8, 9, 9, 0, 1, 0, 9],
  demands := [(3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0528_valid : lpqSparseCertificateCheck lpqOrder10Cert0528 = true := by
  decide +kernel

theorem lpqOrder10Cert0528_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0528 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0528_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0528.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0528 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0528 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0528 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0528 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0528 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0528 lpqOrder10Cert0528_semantic_valid) s

theorem lpqOrder10Cert0528_real_primal_bound (x : Fin lpqOrder10Cert0528.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0528 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0528 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0528 lpqOrder10Cert0528_valid x h

def lpqOrder10Cert0529 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1609,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 2, 1, 8, 8, 8, 3, 9, 9, 0, 1, 3, 3, 9, 9, 8, 9, 4, 9, 0, 1, 0, 4, 9, 9, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0529_valid : lpqSparseCertificateCheck lpqOrder10Cert0529 = true := by
  decide +kernel

theorem lpqOrder10Cert0529_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0529 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0529_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0529.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0529 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0529 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0529 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0529 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0529 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0529 lpqOrder10Cert0529_semantic_valid) s

theorem lpqOrder10Cert0529_real_primal_bound (x : Fin lpqOrder10Cert0529.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0529 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0529 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0529 lpqOrder10Cert0529_valid x h

def lpqOrder10Cert0530 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1610,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 1, 3, 3, 8, 9, 9, 9, 4, 9, 0, 1, 1, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0530_valid : lpqSparseCertificateCheck lpqOrder10Cert0530 = true := by
  decide +kernel

theorem lpqOrder10Cert0530_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0530 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0530_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0530.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0530 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0530 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0530 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0530 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0530 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0530 lpqOrder10Cert0530_semantic_valid) s

theorem lpqOrder10Cert0530_real_primal_bound (x : Fin lpqOrder10Cert0530.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0530 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0530 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0530 lpqOrder10Cert0530_valid x h

def lpqOrder10Cert0531 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1611,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 1, 3, 3, 9, 9, 9, 9, 4, 9, 0, 1, 0, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0531_valid : lpqSparseCertificateCheck lpqOrder10Cert0531 = true := by
  decide +kernel

theorem lpqOrder10Cert0531_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0531 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0531_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0531.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0531 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0531 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0531 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0531 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0531 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0531 lpqOrder10Cert0531_semantic_valid) s

theorem lpqOrder10Cert0531_real_primal_bound (x : Fin lpqOrder10Cert0531.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0531 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0531 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0531 lpqOrder10Cert0531_valid x h

def lpqOrder10Cert0532 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1633,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 4, 2, 3, 1, 3, 1, 4, 2, 0, 4, 6, 4, 5, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 4, 4, 6, 2, 0, 4, 5, 5, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 3, 5, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 3, 5, 3, 4, 0, 4, 2, 3, 3, 5, 1, 1, 3, 4, 4, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 8, 9, 0, 1, 3, 0, 9, 1, 7, 9, 8, 9, 0, 1, 3, 1, 9, 7, 2, 9, 8, 9, 0, 2, 3, 1, 9, 9, 7, 3, 8, 9, 0, 1, 3, 3, 9, 9, 7, 8, 4, 9, 0, 1, 4, 3, 9, 9, 7, 9, 8, 5, 0, 1, 3, 5, 6, 9, 7, 9, 8, 9, 6, 1, 3, 0, 9, 7, 7, 9, 8, 9, 0, 7, 3, 1, 9, 9, 7, 8, 8, 9, 0, 1, 8, 3, 9, 9, 7, 9, 8, 9, 0, 1, 3, 9],
  demands := [(0, 2), (0, 4), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ))), (136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0532_valid : lpqSparseCertificateCheck lpqOrder10Cert0532 = true := by
  decide +kernel

theorem lpqOrder10Cert0532_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0532 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0532_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0532.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0532 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0532 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0532 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0532 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0532 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0532 lpqOrder10Cert0532_semantic_valid) s

theorem lpqOrder10Cert0532_real_primal_bound (x : Fin lpqOrder10Cert0532.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0532 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0532 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0532 lpqOrder10Cert0532_valid x h

def lpqOrder10Cert0533 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1635,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 4, 2, 3, 1, 3, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 4, 5, 5, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 3, 5, 3, 4, 0, 4, 2, 3, 3, 3, 1, 1, 3, 4, 4, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 8, 9, 0, 1, 3, 0, 9, 1, 7, 9, 8, 9, 0, 1, 3, 1, 9, 7, 2, 9, 8, 9, 0, 2, 3, 2, 9, 9, 9, 3, 8, 9, 0, 1, 3, 3, 9, 9, 9, 8, 4, 9, 0, 1, 4, 3, 9, 9, 9, 9, 8, 5, 0, 1, 3, 5, 6, 9, 9, 9, 8, 9, 6, 1, 3, 0, 9, 7, 7, 9, 8, 9, 0, 7, 3, 1, 9, 9, 9, 8, 8, 9, 0, 1, 8, 3, 9, 9, 9, 9, 8, 9, 0, 1, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (4, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0533_valid : lpqSparseCertificateCheck lpqOrder10Cert0533 = true := by
  decide +kernel

theorem lpqOrder10Cert0533_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0533 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0533_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0533.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0533 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0533 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0533 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0533 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0533 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0533 lpqOrder10Cert0533_semantic_valid) s

theorem lpqOrder10Cert0533_real_primal_bound (x : Fin lpqOrder10Cert0533.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0533 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0533 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0533 lpqOrder10Cert0533_valid x h

def lpqOrder10Cert0534 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1637,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 4, 2, 3, 3, 3, 1, 1, 3, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 3, 0, 9, 1, 7, 9, 9, 9, 0, 1, 3, 1, 9, 7, 2, 9, 9, 9, 0, 2, 3, 2, 9, 9, 9, 3, 8, 9, 0, 1, 3, 3, 9, 9, 9, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 3, 5, 6, 9, 9, 9, 9, 9, 6, 1, 3, 0, 9, 7, 7, 9, 9, 9, 0, 7, 3, 1, 9, 9, 9, 8, 8, 9, 0, 1, 8, 3, 9, 9, 9, 9, 9, 9, 0, 1, 3, 9],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0534_valid : lpqSparseCertificateCheck lpqOrder10Cert0534 = true := by
  decide +kernel

theorem lpqOrder10Cert0534_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0534 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0534_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0534.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0534 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0534 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0534 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0534 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0534 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0534 lpqOrder10Cert0534_semantic_valid) s

theorem lpqOrder10Cert0534_real_primal_bound (x : Fin lpqOrder10Cert0534.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0534 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0534 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0534 lpqOrder10Cert0534_valid x h

def lpqOrder10Cert0535 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1643,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 4, 5, 5, 5, 1, 3, 4, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 3, 3, 5, 3, 2, 0, 4, 4, 2, 1, 1, 3, 5, 3, 4, 4, 0, 4, 2, 3, 3, 1, 1, 3, 4, 4, 4, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 2, 2, 4, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 8, 8, 1, 7, 8, 9, 9, 0, 1, 1, 8, 8, 7, 2, 8, 9, 9, 0, 2, 1, 8, 8, 8, 7, 3, 9, 9, 0, 1, 3, 8, 8, 8, 7, 8, 4, 9, 0, 1, 9, 4, 8, 8, 7, 8, 9, 5, 0, 1, 9, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 8, 8, 7, 7, 8, 9, 9, 0, 7, 1, 8, 8, 8, 7, 8, 9, 9, 0, 1, 8, 8, 8, 8, 7, 8, 9, 9, 0, 1, 9, 9],
  demands := [(0, 2), (2, 3), (2, 9), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (2 : ℚ))), (98, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0535_valid : lpqSparseCertificateCheck lpqOrder10Cert0535 = true := by
  decide +kernel

theorem lpqOrder10Cert0535_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0535 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0535_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0535.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0535 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0535 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0535 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0535 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0535 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0535 lpqOrder10Cert0535_semantic_valid) s

theorem lpqOrder10Cert0535_real_primal_bound (x : Fin lpqOrder10Cert0535.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0535 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0535 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0535 lpqOrder10Cert0535_valid x h

def lpqOrder10Cert0536 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1645,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 3, 3, 3, 3, 2, 0, 4, 4, 2, 1, 1, 3, 3, 3, 4, 4, 0, 4, 2, 3, 3, 1, 1, 3, 4, 4, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 8, 8, 1, 7, 8, 9, 9, 0, 1, 1, 8, 8, 7, 2, 8, 9, 9, 0, 2, 2, 8, 8, 8, 8, 3, 9, 9, 0, 1, 3, 8, 8, 8, 8, 8, 4, 9, 0, 1, 9, 4, 8, 8, 8, 8, 9, 5, 0, 1, 9, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 8, 8, 7, 7, 8, 9, 9, 0, 7, 1, 8, 8, 8, 8, 8, 9, 9, 0, 1, 8, 8, 8, 8, 8, 8, 9, 9, 0, 1, 9, 9],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0536_valid : lpqSparseCertificateCheck lpqOrder10Cert0536 = true := by
  decide +kernel

theorem lpqOrder10Cert0536_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0536 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0536_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0536.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0536 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0536 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0536 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0536 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0536 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0536 lpqOrder10Cert0536_semantic_valid) s

theorem lpqOrder10Cert0536_real_primal_bound (x : Fin lpqOrder10Cert0536.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0536 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0536 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0536 lpqOrder10Cert0536_valid x h

def lpqOrder10Cert0537 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1648,
  edges := [(0, 6), (0, 9), (1, 7), (2, 7), (3, 8), (4, 8), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 1, 1, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 3, 2, 1, 2, 2, 1, 3, 0, 2, 4, 4, 3, 4, 1, 3, 2, 3, 2, 0, 4, 4, 3, 4, 1, 3, 2, 3, 4, 4, 0, 2, 3, 4, 3, 1, 2, 3, 4, 4, 2, 0, 3, 4, 3, 1, 2, 2, 3, 3, 3, 3, 0, 3, 2, 2, 1, 1, 4, 4, 4, 4, 3, 0, 3, 3, 2, 2, 1, 1, 3, 3, 2, 3, 0, 2, 1, 2, 3, 3, 1, 1, 2, 3, 2, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 1, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 9, 9, 0, 9, 1, 7, 8, 8, 9, 0, 1, 9, 7, 9, 7, 2, 8, 8, 9, 0, 2, 9, 7, 9, 7, 7, 3, 8, 9, 0, 9, 3, 8, 9, 7, 7, 8, 4, 9, 0, 9, 4, 8, 9, 7, 7, 8, 8, 5, 0, 9, 9, 5, 6, 7, 7, 8, 8, 9, 6, 9, 9, 0, 9, 7, 7, 8, 8, 9, 0, 7, 9, 7, 9, 7, 7, 8, 8, 9, 0, 9, 8, 8, 9, 7, 7, 8, 8, 9, 0, 9, 9, 9],
  demands := [(1, 3), (1, 4), (1, 6), (2, 3), (2, 4), (2, 6), (3, 6), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (67, ((25 : ℚ) / (2 : ℚ))), (140, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0537_valid : lpqSparseCertificateCheck lpqOrder10Cert0537 = true := by
  decide +kernel

theorem lpqOrder10Cert0537_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0537 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0537_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0537.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0537 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0537 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0537 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0537 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0537 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0537 lpqOrder10Cert0537_semantic_valid) s

theorem lpqOrder10Cert0537_real_primal_bound (x : Fin lpqOrder10Cert0537.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0537 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0537 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0537 lpqOrder10Cert0537_valid x h

def lpqOrder10Cert0538 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1655,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 4, 4, 4, 0, 2, 3, 5, 3, 1, 2, 4, 4, 4, 2, 0, 3, 5, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 5, 5, 4, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 0, 8, 7, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 1, 3, 0, 9, 8, 8, 8, 4, 9, 0, 1, 0, 4, 9, 8, 8, 8, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 0, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 8, 8, 8, 9, 9, 0, 1, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0538_valid : lpqSparseCertificateCheck lpqOrder10Cert0538 = true := by
  decide +kernel

theorem lpqOrder10Cert0538_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0538 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0538_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0538.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0538 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0538 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0538 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0538 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0538 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0538 lpqOrder10Cert0538_semantic_valid) s

theorem lpqOrder10Cert0538_real_primal_bound (x : Fin lpqOrder10Cert0538.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0538 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0538 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0538 lpqOrder10Cert0538_valid x h

def lpqOrder10Cert0539 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1656,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 2, 3, 1, 3, 1, 4, 2, 0, 4, 6, 4, 5, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 6, 2, 0, 4, 3, 5, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 5, 3, 4, 0, 4, 2, 1, 3, 5, 1, 1, 3, 2, 4, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 9, 0, 1, 0, 0, 9, 1, 7, 9, 8, 9, 0, 1, 0, 1, 9, 7, 2, 9, 8, 9, 0, 2, 0, 1, 8, 9, 7, 3, 8, 9, 0, 1, 3, 3, 8, 9, 7, 8, 4, 9, 0, 1, 4, 0, 9, 9, 7, 9, 8, 5, 0, 1, 0, 5, 6, 9, 7, 8, 8, 9, 6, 1, 0, 0, 9, 7, 7, 9, 8, 9, 0, 7, 0, 1, 8, 9, 7, 8, 8, 9, 0, 1, 8, 0, 9, 9, 7, 9, 8, 9, 0, 1, 0, 9],
  demands := [(0, 2), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(8, ((24 : ℚ) / (1 : ℚ))), (67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0539_valid : lpqSparseCertificateCheck lpqOrder10Cert0539 = true := by
  decide +kernel

theorem lpqOrder10Cert0539_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0539 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0539_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0539.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0539 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0539 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0539 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0539 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0539 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0539 lpqOrder10Cert0539_semantic_valid) s

theorem lpqOrder10Cert0539_real_primal_bound (x : Fin lpqOrder10Cert0539.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0539 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0539 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0539 lpqOrder10Cert0539_valid x h

def lpqOrder10Cert0540 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1657,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 4, 1, 5, 1, 3, 4, 0, 2, 2, 4, 2, 5, 1, 3, 1, 4, 2, 0, 2, 4, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 4, 3, 5, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 5, 5, 3, 3, 5, 0, 6, 2, 4, 5, 1, 1, 3, 5, 3, 6, 0, 4, 2, 1, 3, 3, 1, 1, 3, 2, 4, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 9, 0, 1, 0, 3, 8, 1, 7, 9, 8, 9, 0, 1, 3, 1, 8, 7, 2, 9, 8, 9, 0, 2, 3, 2, 8, 9, 9, 3, 8, 9, 0, 1, 3, 3, 8, 9, 9, 8, 4, 9, 0, 1, 4, 3, 8, 9, 9, 9, 8, 5, 0, 1, 3, 5, 6, 9, 9, 8, 8, 9, 6, 1, 0, 3, 8, 7, 7, 9, 8, 9, 0, 7, 3, 1, 8, 9, 9, 8, 8, 9, 0, 1, 8, 3, 8, 9, 9, 9, 8, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (0, 5), (1, 4), (2, 4), (4, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0540_valid : lpqSparseCertificateCheck lpqOrder10Cert0540 = true := by
  decide +kernel

theorem lpqOrder10Cert0540_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0540 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0540_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0540.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0540 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0540 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0540 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0540 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0540 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0540 lpqOrder10Cert0540_semantic_valid) s

theorem lpqOrder10Cert0540_real_primal_bound (x : Fin lpqOrder10Cert0540.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0540 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0540 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0540 lpqOrder10Cert0540_valid x h

def lpqOrder10Cert0541 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1658,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 2, 3, 1, 3, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 4, 3, 5, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 5, 3, 4, 0, 4, 2, 1, 3, 3, 1, 1, 3, 2, 4, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 9, 0, 1, 0, 0, 9, 1, 7, 9, 8, 9, 0, 1, 0, 1, 9, 7, 2, 9, 8, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 9, 0, 1, 3, 3, 8, 9, 9, 8, 4, 9, 0, 1, 4, 0, 9, 9, 9, 9, 8, 5, 0, 1, 0, 5, 6, 9, 9, 8, 8, 9, 6, 1, 0, 0, 9, 7, 7, 9, 8, 9, 0, 7, 0, 1, 8, 9, 9, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 8, 9, 0, 1, 0, 9],
  demands := [(1, 4), (2, 4), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0541_valid : lpqSparseCertificateCheck lpqOrder10Cert0541 = true := by
  decide +kernel

theorem lpqOrder10Cert0541_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0541 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0541_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0541.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0541 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0541 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0541 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0541 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0541 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0541 lpqOrder10Cert0541_semantic_valid) s

theorem lpqOrder10Cert0541_real_primal_bound (x : Fin lpqOrder10Cert0541.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0541 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0541 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0541 lpqOrder10Cert0541_valid x h

def lpqOrder10Cert0542 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1660,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 6, 2, 2, 4, 1, 5, 1, 3, 4, 0, 2, 2, 2, 2, 5, 1, 3, 1, 6, 2, 0, 4, 4, 4, 7, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 5, 3, 3, 1, 1, 5, 7, 3, 3, 5, 0, 6, 2, 4, 5, 1, 1, 3, 3, 3, 6, 0, 4, 2, 1, 3, 5, 1, 1, 3, 2, 4, 0, 2, 3, 1, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 9, 0, 1, 0, 3, 8, 1, 7, 9, 9, 9, 0, 1, 3, 1, 8, 7, 2, 9, 9, 9, 0, 2, 3, 1, 8, 9, 7, 3, 8, 9, 0, 1, 3, 3, 8, 9, 7, 8, 4, 9, 0, 1, 4, 4, 8, 9, 7, 9, 9, 5, 0, 1, 3, 5, 6, 9, 7, 8, 8, 9, 6, 1, 0, 3, 8, 7, 7, 9, 9, 9, 0, 7, 3, 1, 8, 9, 7, 8, 8, 9, 0, 1, 8, 3, 8, 9, 7, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (0, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(66, ((49 : ℚ) / (2 : ℚ))), (413, ((1 : ℚ) / (2 : ℚ))), (479, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0542_valid : lpqSparseCertificateCheck lpqOrder10Cert0542 = true := by
  decide +kernel

theorem lpqOrder10Cert0542_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0542 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0542_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0542.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0542 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0542 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0542 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0542 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0542 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0542 lpqOrder10Cert0542_semantic_valid) s

theorem lpqOrder10Cert0542_real_primal_bound (x : Fin lpqOrder10Cert0542.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0542 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0542 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0542 lpqOrder10Cert0542_valid x h

def lpqOrder10Cert0543 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1661,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 4, 2, 0, 4, 4, 4, 5, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 4, 2, 1, 3, 5, 1, 1, 3, 2, 4, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 9, 0, 1, 0, 0, 9, 1, 7, 9, 9, 9, 0, 1, 0, 1, 9, 7, 2, 9, 9, 9, 0, 2, 0, 1, 8, 9, 7, 3, 8, 9, 0, 1, 3, 3, 8, 9, 7, 8, 4, 9, 0, 1, 4, 4, 9, 9, 7, 9, 9, 5, 0, 1, 0, 5, 6, 9, 7, 8, 8, 9, 6, 1, 0, 0, 9, 7, 7, 9, 9, 9, 0, 7, 0, 1, 8, 9, 7, 8, 8, 9, 0, 1, 8, 0, 9, 9, 7, 9, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0543_valid : lpqSparseCertificateCheck lpqOrder10Cert0543 = true := by
  decide +kernel

theorem lpqOrder10Cert0543_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0543 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0543_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0543.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0543 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0543 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0543 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0543 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0543 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0543 lpqOrder10Cert0543_semantic_valid) s

theorem lpqOrder10Cert0543_real_primal_bound (x : Fin lpqOrder10Cert0543.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0543 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0543 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0543 lpqOrder10Cert0543_valid x h

def lpqOrder10Cert0544 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1662,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 4, 1, 5, 1, 3, 4, 0, 2, 2, 2, 2, 5, 1, 3, 1, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 5, 5, 3, 3, 5, 0, 6, 2, 4, 5, 1, 1, 3, 3, 3, 6, 0, 4, 2, 1, 3, 3, 1, 1, 3, 2, 4, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 9, 0, 1, 0, 3, 8, 1, 7, 9, 9, 9, 0, 1, 3, 1, 8, 7, 2, 9, 9, 9, 0, 2, 3, 2, 8, 9, 9, 3, 8, 9, 0, 1, 3, 3, 8, 9, 9, 8, 4, 9, 0, 1, 4, 4, 8, 9, 9, 9, 9, 5, 0, 1, 3, 5, 6, 9, 9, 8, 8, 9, 6, 1, 0, 3, 8, 7, 7, 9, 9, 9, 0, 7, 3, 1, 8, 9, 9, 8, 8, 9, 0, 1, 8, 3, 8, 9, 9, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (0, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0544_valid : lpqSparseCertificateCheck lpqOrder10Cert0544 = true := by
  decide +kernel

theorem lpqOrder10Cert0544_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0544 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0544_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0544.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0544 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0544 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0544 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0544 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0544 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0544 lpqOrder10Cert0544_semantic_valid) s

theorem lpqOrder10Cert0544_real_primal_bound (x : Fin lpqOrder10Cert0544.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0544 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0544 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0544 lpqOrder10Cert0544_valid x h

def lpqOrder10Cert0545 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1663,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 4, 2, 1, 3, 3, 1, 1, 3, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 9, 0, 1, 0, 0, 9, 1, 7, 9, 9, 9, 0, 1, 0, 1, 9, 7, 2, 9, 9, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 9, 0, 1, 3, 3, 8, 9, 9, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 9, 9, 8, 8, 9, 6, 1, 0, 0, 9, 7, 7, 9, 9, 9, 0, 7, 0, 1, 8, 9, 9, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0545_valid : lpqSparseCertificateCheck lpqOrder10Cert0545 = true := by
  decide +kernel

theorem lpqOrder10Cert0545_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0545 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0545_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0545.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0545 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0545 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0545 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0545 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0545 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0545 lpqOrder10Cert0545_semantic_valid) s

theorem lpqOrder10Cert0545_real_primal_bound (x : Fin lpqOrder10Cert0545.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0545 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0545 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0545 lpqOrder10Cert0545_valid x h

def lpqOrder10Cert0546 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1670,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 5, 5, 3, 1, 1, 4, 4, 2, 0, 4, 7, 7, 5, 1, 3, 6, 2, 2, 4, 0, 5, 5, 3, 3, 1, 4, 3, 5, 7, 5, 0, 2, 2, 6, 4, 1, 3, 5, 7, 5, 2, 0, 2, 6, 4, 1, 1, 3, 5, 3, 2, 2, 0, 4, 2, 1, 3, 1, 1, 3, 6, 6, 4, 0, 2, 5, 1, 1, 3, 1, 4, 4, 2, 2, 0, 3, 2, 4, 6, 4, 1, 1, 1, 5, 3, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 6, 8, 1, 7, 8, 9, 9, 0, 1, 1, 6, 8, 7, 2, 8, 9, 9, 0, 2, 1, 6, 8, 8, 7, 3, 9, 9, 0, 1, 3, 6, 6, 8, 7, 8, 4, 9, 9, 1, 0, 4, 6, 8, 7, 8, 9, 5, 9, 1, 0, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 6, 8, 7, 7, 8, 9, 9, 0, 7, 1, 6, 8, 8, 7, 8, 9, 9, 0, 1, 8, 6, 6, 8, 7, 8, 9, 9, 9, 1, 0, 9],
  demands := [(0, 2), (1, 9), (2, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(66, ((24 : ℚ) / (1 : ℚ))), (199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0546_valid : lpqSparseCertificateCheck lpqOrder10Cert0546 = true := by
  decide +kernel

theorem lpqOrder10Cert0546_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0546 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0546_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0546.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0546 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0546 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0546 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0546 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0546 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0546 lpqOrder10Cert0546_semantic_valid) s

theorem lpqOrder10Cert0546_real_primal_bound (x : Fin lpqOrder10Cert0546.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0546 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0546 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0546 lpqOrder10Cert0546_valid x h

def lpqOrder10Cert0547 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1671,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 5, 5, 3, 1, 1, 4, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 5, 5, 5, 0, 2, 2, 6, 4, 1, 3, 5, 5, 5, 2, 0, 2, 6, 4, 1, 1, 3, 3, 3, 2, 2, 0, 4, 2, 1, 3, 1, 1, 3, 6, 6, 4, 0, 2, 5, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 4, 4, 4, 1, 1, 1, 5, 3, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 6, 8, 1, 7, 8, 9, 9, 0, 1, 1, 6, 8, 7, 2, 8, 9, 9, 0, 2, 2, 6, 8, 8, 8, 3, 9, 9, 0, 1, 3, 6, 6, 8, 8, 8, 4, 9, 9, 1, 0, 4, 6, 8, 8, 8, 9, 5, 9, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 6, 8, 7, 7, 8, 9, 9, 0, 7, 1, 6, 8, 8, 8, 8, 9, 9, 0, 1, 8, 6, 6, 8, 8, 8, 9, 9, 9, 1, 0, 9],
  demands := [(1, 9), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(199, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0547_valid : lpqSparseCertificateCheck lpqOrder10Cert0547 = true := by
  decide +kernel

theorem lpqOrder10Cert0547_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0547 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0547_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0547.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0547 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0547 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0547 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0547 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0547 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0547 lpqOrder10Cert0547_semantic_valid) s

theorem lpqOrder10Cert0547_real_primal_bound (x : Fin lpqOrder10Cert0547.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0547 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0547 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0547 lpqOrder10Cert0547_valid x h

def lpqOrder10Cert0548 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1680,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (4, 8), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 2, 1, 1, 3, 0, 2, 5, 5, 3, 4, 1, 4, 2, 3, 2, 0, 5, 5, 3, 4, 1, 4, 2, 2, 5, 5, 0, 2, 4, 3, 4, 1, 3, 2, 5, 5, 2, 0, 4, 3, 4, 1, 3, 2, 3, 3, 4, 4, 0, 3, 2, 3, 1, 1, 4, 4, 3, 3, 3, 0, 3, 2, 2, 2, 1, 1, 4, 4, 2, 3, 0, 3, 1, 1, 4, 4, 1, 1, 3, 2, 3, 0, 2, 1, 2, 2, 3, 3, 1, 2, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 9, 0, 0, 9, 1, 7, 8, 8, 9, 0, 1, 0, 7, 9, 7, 2, 8, 8, 9, 0, 2, 0, 7, 8, 7, 7, 3, 8, 9, 0, 9, 3, 0, 8, 7, 7, 8, 4, 9, 0, 9, 4, 0, 9, 7, 7, 8, 8, 5, 0, 9, 0, 5, 6, 7, 7, 8, 8, 9, 6, 9, 0, 0, 9, 7, 7, 8, 8, 9, 0, 7, 0, 7, 8, 7, 7, 8, 8, 9, 0, 9, 8, 0, 9, 7, 7, 8, 8, 9, 0, 9, 0, 9],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (3, 5), (3, 7), (4, 5), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0548_valid : lpqSparseCertificateCheck lpqOrder10Cert0548 = true := by
  decide +kernel

theorem lpqOrder10Cert0548_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0548 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0548_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0548.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0548 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0548 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0548 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0548 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0548 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0548 lpqOrder10Cert0548_semantic_valid) s

theorem lpqOrder10Cert0548_real_primal_bound (x : Fin lpqOrder10Cert0548.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0548 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0548 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0548 lpqOrder10Cert0548_valid x h

def lpqOrder10Cert0549 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1681,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 2, 1, 1, 3, 0, 2, 3, 5, 3, 4, 1, 4, 2, 3, 2, 0, 3, 5, 3, 4, 1, 4, 2, 2, 3, 3, 0, 2, 2, 3, 2, 1, 1, 2, 5, 5, 2, 0, 4, 3, 4, 1, 3, 2, 3, 3, 2, 4, 0, 3, 2, 3, 1, 1, 4, 4, 3, 3, 3, 0, 3, 2, 2, 2, 1, 1, 2, 4, 2, 3, 0, 3, 1, 1, 4, 4, 1, 1, 3, 2, 3, 0, 2, 1, 2, 2, 1, 3, 1, 2, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 9, 0, 0, 9, 1, 7, 9, 8, 9, 0, 1, 0, 7, 9, 7, 2, 9, 8, 9, 0, 2, 0, 7, 8, 7, 7, 3, 8, 9, 0, 9, 3, 3, 8, 7, 7, 8, 4, 9, 0, 9, 4, 0, 9, 7, 7, 9, 8, 5, 0, 9, 0, 5, 6, 7, 7, 8, 8, 9, 6, 9, 0, 0, 9, 7, 7, 9, 8, 9, 0, 7, 0, 7, 8, 7, 7, 8, 8, 9, 0, 9, 8, 0, 9, 7, 7, 9, 8, 9, 0, 9, 0, 9],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8), (4, 5), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(83, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0549_valid : lpqSparseCertificateCheck lpqOrder10Cert0549 = true := by
  decide +kernel

theorem lpqOrder10Cert0549_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0549 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0549_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0549.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0549 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0549 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0549 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0549 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0549 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0549 lpqOrder10Cert0549_semantic_valid) s

theorem lpqOrder10Cert0549_real_primal_bound (x : Fin lpqOrder10Cert0549.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0549 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0549 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0549 lpqOrder10Cert0549_valid x h

def lpqOrder10Cert0550 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1682,
  edges := [(0, 6), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 5, 2, 2, 4, 1, 4, 1, 3, 5, 0, 2, 3, 3, 3, 6, 1, 4, 2, 5, 2, 0, 3, 3, 3, 6, 1, 4, 2, 2, 3, 3, 0, 2, 2, 3, 2, 1, 1, 2, 3, 3, 2, 0, 2, 3, 2, 1, 1, 4, 3, 3, 2, 2, 0, 5, 2, 3, 1, 1, 6, 6, 3, 3, 5, 0, 5, 2, 4, 4, 1, 1, 2, 2, 2, 5, 0, 3, 1, 1, 4, 4, 1, 1, 3, 2, 3, 0, 2, 3, 2, 2, 1, 1, 1, 4, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 9, 0, 3, 8, 1, 7, 9, 9, 9, 0, 1, 3, 7, 8, 7, 2, 9, 9, 9, 0, 2, 3, 7, 8, 7, 7, 3, 8, 9, 0, 9, 3, 3, 8, 7, 7, 8, 4, 9, 0, 9, 4, 4, 8, 7, 7, 9, 9, 5, 0, 9, 3, 5, 6, 7, 7, 8, 8, 9, 6, 9, 0, 3, 8, 7, 7, 9, 9, 9, 0, 7, 3, 7, 8, 7, 7, 8, 8, 9, 0, 9, 8, 3, 8, 7, 7, 9, 9, 9, 0, 9, 3, 9],
  demands := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 6), (2, 8), (6, 9)],
  weights := [25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(67, ((24 : ℚ) / (1 : ℚ))), (339, ((1 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0550_valid : lpqSparseCertificateCheck lpqOrder10Cert0550 = true := by
  decide +kernel

theorem lpqOrder10Cert0550_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0550 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0550_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0550.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0550 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0550 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0550 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0550 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0550 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0550 lpqOrder10Cert0550_semantic_valid) s

theorem lpqOrder10Cert0550_real_primal_bound (x : Fin lpqOrder10Cert0550.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0550 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0550 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0550 lpqOrder10Cert0550_valid x h

def lpqOrder10Cert0551 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1683,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 2, 1, 1, 3, 0, 2, 3, 3, 3, 4, 1, 4, 2, 3, 2, 0, 3, 3, 3, 4, 1, 4, 2, 2, 3, 3, 0, 2, 2, 3, 2, 1, 1, 2, 3, 3, 2, 0, 2, 3, 2, 1, 1, 2, 3, 3, 2, 2, 0, 3, 2, 3, 1, 1, 4, 4, 3, 3, 3, 0, 3, 2, 2, 2, 1, 1, 2, 2, 2, 3, 0, 3, 1, 1, 4, 4, 1, 1, 3, 2, 3, 0, 2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 9, 0, 0, 9, 1, 7, 9, 9, 9, 0, 1, 0, 7, 9, 7, 2, 9, 9, 9, 0, 2, 0, 7, 8, 7, 7, 3, 8, 9, 0, 9, 3, 3, 8, 7, 7, 8, 4, 9, 0, 9, 4, 4, 9, 7, 7, 9, 9, 5, 0, 9, 0, 5, 6, 7, 7, 8, 8, 9, 6, 9, 0, 0, 9, 7, 7, 9, 9, 9, 0, 7, 0, 7, 8, 7, 7, 8, 8, 9, 0, 9, 8, 0, 9, 7, 7, 9, 9, 9, 0, 9, 0, 9],
  demands := [(1, 6), (1, 8), (2, 6), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0551_valid : lpqSparseCertificateCheck lpqOrder10Cert0551 = true := by
  decide +kernel

theorem lpqOrder10Cert0551_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0551 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0551_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0551.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0551 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0551 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0551 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0551 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0551 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0551 lpqOrder10Cert0551_semantic_valid) s

theorem lpqOrder10Cert0551_real_primal_bound (x : Fin lpqOrder10Cert0551.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0551 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0551 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0551 lpqOrder10Cert0551_valid x h

def lpqOrder10Cert0552 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1686,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 4, 2, 0, 2, 6, 6, 5, 3, 1, 5, 4, 2, 2, 0, 6, 6, 5, 3, 1, 5, 2, 4, 6, 6, 0, 2, 3, 3, 5, 1, 2, 4, 6, 6, 2, 0, 3, 3, 5, 1, 1, 3, 5, 5, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 5, 5, 4, 2, 0, 4, 1, 3, 5, 5, 1, 1, 2, 2, 4, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 0, 7, 8, 2, 8, 9, 9, 0, 1, 2, 0, 7, 8, 8, 3, 9, 9, 0, 1, 3, 0, 9, 7, 8, 8, 4, 9, 0, 0, 1, 4, 9, 7, 8, 8, 9, 5, 0, 0, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 0, 7, 7, 8, 8, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 7, 8, 8, 9, 9, 0, 0, 1, 9],
  demands := [(0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 49, 25, 25],
  dualCuts := [(135, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0552_valid : lpqSparseCertificateCheck lpqOrder10Cert0552 = true := by
  decide +kernel

theorem lpqOrder10Cert0552_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0552 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0552_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0552.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0552 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0552 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0552 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0552 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0552 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0552 lpqOrder10Cert0552_semantic_valid) s

theorem lpqOrder10Cert0552_real_primal_bound (x : Fin lpqOrder10Cert0552.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0552 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0552 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0552 lpqOrder10Cert0552_valid x h

def lpqOrder10Cert0553 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1689,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 4, 2, 1, 3, 0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 3, 3, 4, 3, 1, 2, 2, 3, 3, 3, 0, 2, 3, 4, 2, 1, 2, 3, 3, 3, 2, 0, 3, 4, 2, 1, 1, 4, 4, 4, 3, 3, 0, 5, 3, 2, 4, 1, 1, 3, 4, 4, 5, 0, 2, 3, 2, 1, 1, 1, 2, 2, 3, 2, 0, 1, 1, 2, 2, 2, 1, 1, 2, 3, 1, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 9, 0, 9, 1, 7, 8, 9, 9, 0, 1, 1, 8, 9, 7, 2, 8, 9, 9, 0, 2, 2, 8, 9, 8, 8, 3, 9, 9, 0, 1, 3, 8, 9, 8, 8, 8, 4, 9, 0, 1, 9, 4, 9, 8, 8, 8, 9, 5, 0, 1, 9, 5, 6, 8, 8, 8, 9, 9, 6, 1, 9, 0, 9, 7, 7, 8, 9, 9, 0, 7, 1, 8, 9, 8, 8, 8, 9, 9, 0, 1, 8, 8, 9, 8, 8, 8, 9, 9, 0, 1, 9, 9],
  demands := [(0, 7), (1, 6), (2, 6), (3, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0553_valid : lpqSparseCertificateCheck lpqOrder10Cert0553 = true := by
  decide +kernel

theorem lpqOrder10Cert0553_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0553 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0553_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0553.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0553 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0553 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0553 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0553 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0553 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0553 lpqOrder10Cert0553_semantic_valid) s

theorem lpqOrder10Cert0553_real_primal_bound (x : Fin lpqOrder10Cert0553.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0553 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0553 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0553 lpqOrder10Cert0553_valid x h

def lpqOrder10Cert0554 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1691,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 4, 5, 5, 5, 1, 3, 4, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 3, 3, 5, 3, 0, 2, 2, 4, 2, 1, 3, 3, 5, 3, 2, 0, 2, 4, 2, 1, 1, 3, 5, 3, 2, 2, 0, 4, 2, 1, 3, 1, 1, 3, 4, 4, 4, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 2, 2, 4, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 6, 8, 1, 7, 8, 9, 9, 0, 1, 1, 8, 8, 7, 2, 8, 9, 9, 0, 2, 1, 8, 8, 8, 7, 3, 9, 9, 0, 1, 3, 8, 6, 8, 7, 8, 4, 9, 9, 1, 9, 4, 6, 8, 7, 8, 9, 5, 9, 1, 9, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 6, 8, 7, 7, 8, 9, 9, 0, 7, 1, 8, 8, 8, 7, 8, 9, 9, 0, 1, 8, 8, 6, 8, 7, 8, 9, 9, 9, 1, 9, 9],
  demands := [(0, 2), (2, 3), (2, 9), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0554_valid : lpqSparseCertificateCheck lpqOrder10Cert0554 = true := by
  decide +kernel

theorem lpqOrder10Cert0554_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0554 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0554_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0554.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0554 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0554 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0554 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0554 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0554 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0554 lpqOrder10Cert0554_semantic_valid) s

theorem lpqOrder10Cert0554_real_primal_bound (x : Fin lpqOrder10Cert0554.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0554 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0554 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0554 lpqOrder10Cert0554_valid x h

def lpqOrder10Cert0555 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1692,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 3, 3, 3, 2, 2, 0, 4, 2, 1, 3, 1, 1, 3, 4, 4, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 6, 8, 1, 7, 8, 9, 9, 0, 1, 1, 8, 8, 7, 2, 8, 9, 9, 0, 2, 2, 8, 8, 8, 8, 3, 9, 9, 0, 1, 3, 8, 6, 8, 8, 8, 4, 9, 9, 1, 9, 4, 6, 8, 8, 8, 9, 5, 9, 1, 9, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 6, 8, 7, 7, 8, 9, 9, 0, 7, 1, 8, 8, 8, 8, 8, 9, 9, 0, 1, 8, 8, 6, 8, 8, 8, 9, 9, 9, 1, 9, 9],
  demands := [(4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0555_valid : lpqSparseCertificateCheck lpqOrder10Cert0555 = true := by
  decide +kernel

theorem lpqOrder10Cert0555_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0555 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0555_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0555.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0555 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0555 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0555 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0555 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0555 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0555 lpqOrder10Cert0555_semantic_valid) s

theorem lpqOrder10Cert0555_real_primal_bound (x : Fin lpqOrder10Cert0555.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0555 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0555 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0555 lpqOrder10Cert0555_valid x h

def lpqOrder10Cert0556 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1701,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 6, 6, 1, 3, 1, 5, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 4, 2, 0, 4, 2, 2, 5, 1, 3, 1, 2, 2, 4, 0, 6, 6, 3, 3, 1, 5, 6, 4, 2, 6, 0, 2, 7, 3, 5, 1, 6, 4, 2, 6, 2, 0, 7, 3, 5, 1, 1, 3, 5, 3, 7, 7, 0, 4, 2, 6, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 5, 5, 2, 2, 0, 4, 5, 3, 1, 5, 1, 1, 6, 2, 4, 0],
  parents := [0, 8, 7, 8, 9, 9, 0, 1, 0, 2, 8, 1, 7, 8, 9, 9, 0, 1, 1, 2, 8, 7, 2, 8, 9, 9, 0, 2, 1, 2, 8, 8, 7, 3, 9, 9, 0, 1, 3, 2, 8, 7, 9, 8, 4, 9, 0, 2, 1, 4, 8, 7, 9, 8, 9, 5, 0, 2, 1, 5, 6, 8, 7, 8, 9, 9, 6, 1, 0, 2, 8, 7, 7, 8, 9, 9, 0, 7, 1, 2, 8, 8, 7, 8, 9, 9, 0, 1, 8, 2, 8, 7, 9, 8, 9, 9, 0, 2, 1, 9],
  demands := [(0, 2), (0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 49, 25, 25, 25, 49, 49, 25, 49, 25],
  dualCuts := [(346, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0556_valid : lpqSparseCertificateCheck lpqOrder10Cert0556 = true := by
  decide +kernel

theorem lpqOrder10Cert0556_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0556 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0556_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0556.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0556 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0556 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0556 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0556 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0556 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0556 lpqOrder10Cert0556_semantic_valid) s

theorem lpqOrder10Cert0556_real_primal_bound (x : Fin lpqOrder10Cert0556.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0556 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0556 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0556 lpqOrder10Cert0556_valid x h

def lpqOrder10Cert0557 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1702,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 4, 4, 0, 2, 5, 3, 3, 1, 4, 2, 4, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 1, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 2, 1, 8, 8, 8, 3, 9, 9, 0, 1, 3, 1, 8, 9, 7, 8, 4, 9, 0, 1, 1, 4, 8, 9, 7, 8, 9, 5, 0, 1, 1, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 1, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 1, 8, 9, 7, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0557_valid : lpqSparseCertificateCheck lpqOrder10Cert0557 = true := by
  decide +kernel

theorem lpqOrder10Cert0557_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0557 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0557_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0557.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0557 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0557 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0557 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0557 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0557 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0557 lpqOrder10Cert0557_semantic_valid) s

theorem lpqOrder10Cert0557_real_primal_bound (x : Fin lpqOrder10Cert0557.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0557 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0557 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0557 lpqOrder10Cert0557_valid x h

def lpqOrder10Cert0558 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1703,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 6, 2, 2, 4, 1, 5, 1, 3, 4, 0, 2, 2, 4, 2, 5, 1, 3, 1, 6, 2, 0, 4, 6, 4, 7, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 6, 2, 0, 4, 3, 5, 1, 3, 4, 2, 4, 2, 4, 0, 5, 3, 3, 1, 1, 5, 7, 3, 3, 5, 0, 6, 2, 4, 5, 1, 1, 3, 5, 3, 6, 0, 4, 2, 1, 3, 5, 1, 1, 3, 2, 4, 0, 2, 3, 1, 3, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 9, 0, 1, 0, 3, 8, 1, 7, 9, 8, 9, 0, 1, 3, 1, 8, 7, 2, 9, 8, 9, 0, 2, 3, 1, 8, 9, 7, 3, 8, 9, 0, 1, 3, 3, 8, 9, 7, 8, 4, 9, 0, 1, 4, 3, 8, 9, 7, 9, 8, 5, 0, 1, 3, 5, 6, 9, 7, 8, 8, 9, 6, 1, 0, 3, 8, 7, 7, 9, 8, 9, 0, 7, 3, 1, 8, 9, 7, 8, 8, 9, 0, 1, 8, 3, 8, 9, 7, 9, 8, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(66, ((24 : ℚ) / (1 : ℚ))), (339, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0558_valid : lpqSparseCertificateCheck lpqOrder10Cert0558 = true := by
  decide +kernel

theorem lpqOrder10Cert0558_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0558 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0558_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0558.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0558 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0558 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0558 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0558 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0558 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0558 lpqOrder10Cert0558_semantic_valid) s

theorem lpqOrder10Cert0558_real_primal_bound (x : Fin lpqOrder10Cert0558.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0558 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0558 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0558 lpqOrder10Cert0558_valid x h

def lpqOrder10Cert0559 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1704,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 4, 5, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 3, 5, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 3, 4, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 8, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 8, 8, 9, 0, 2, 1, 1, 9, 8, 7, 3, 8, 9, 0, 1, 3, 3, 9, 8, 7, 8, 4, 9, 0, 1, 4, 1, 9, 9, 7, 9, 8, 5, 0, 1, 1, 5, 6, 9, 7, 9, 8, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 1, 9, 8, 7, 8, 8, 9, 0, 1, 8, 1, 9, 9, 7, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 4), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (4 : ℚ))), (8, ((25 : ℚ) / (4 : ℚ))), (203, ((25 : ℚ) / (2 : ℚ))), (471, ((25 : ℚ) / (4 : ℚ))), (477, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0559_valid : lpqSparseCertificateCheck lpqOrder10Cert0559 = true := by
  decide +kernel

theorem lpqOrder10Cert0559_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0559 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0559_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0559.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0559 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0559 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0559 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0559 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0559 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0559 lpqOrder10Cert0559_semantic_valid) s

theorem lpqOrder10Cert0559_real_primal_bound (x : Fin lpqOrder10Cert0559.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0559 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0559 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0559 lpqOrder10Cert0559_valid x h

def lpqOrder10Cert0560 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1706,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 2, 1, 3, 3, 1, 4, 0, 2, 2, 2, 4, 5, 1, 1, 3, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 4, 5, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 5, 3, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 3, 4, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 9, 0, 2, 3, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 2, 9, 7, 2, 9, 8, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 9, 0, 1, 3, 3, 9, 8, 7, 8, 4, 9, 0, 1, 4, 3, 9, 7, 9, 9, 8, 5, 0, 2, 3, 5, 6, 7, 9, 9, 8, 9, 6, 2, 3, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 2, 9, 8, 7, 8, 8, 9, 0, 1, 8, 3, 9, 7, 9, 9, 8, 9, 0, 2, 3, 9],
  demands := [(0, 1), (0, 4), (1, 5), (2, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(201, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0560_valid : lpqSparseCertificateCheck lpqOrder10Cert0560 = true := by
  decide +kernel

theorem lpqOrder10Cert0560_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0560 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0560_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0560.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0560 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0560 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0560 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0560 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0560 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0560 lpqOrder10Cert0560_semantic_valid) s

theorem lpqOrder10Cert0560_real_primal_bound (x : Fin lpqOrder10Cert0560.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0560 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0560 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0560 lpqOrder10Cert0560_valid x h

def lpqOrder10Cert0561 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1708,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 4, 5, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 8, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 9, 8, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 9, 0, 1, 3, 3, 9, 8, 7, 8, 4, 9, 0, 1, 4, 1, 9, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 9, 9, 9, 8, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 1, 9, 8, 7, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 4), (2, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(40, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0561_valid : lpqSparseCertificateCheck lpqOrder10Cert0561 = true := by
  decide +kernel

theorem lpqOrder10Cert0561_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0561 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0561_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0561.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0561 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0561 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0561 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0561 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0561 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0561 lpqOrder10Cert0561_semantic_valid) s

theorem lpqOrder10Cert0561_real_primal_bound (x : Fin lpqOrder10Cert0561.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0561 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0561 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0561 lpqOrder10Cert0561_valid x h

def lpqOrder10Cert0562 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1709,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 6, 2, 2, 2, 1, 5, 3, 1, 4, 0, 2, 2, 2, 4, 5, 1, 1, 3, 6, 2, 0, 4, 4, 6, 7, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 6, 2, 2, 0, 3, 5, 3, 1, 1, 5, 7, 3, 3, 3, 0, 6, 4, 2, 5, 1, 1, 3, 3, 5, 6, 0, 2, 4, 3, 1, 3, 1, 1, 3, 4, 2, 0, 2, 1, 3, 5, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 7, 9, 9, 9, 0, 1, 3, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 3, 9, 7, 2, 8, 8, 9, 0, 2, 1, 3, 9, 8, 7, 3, 8, 9, 0, 1, 3, 3, 9, 8, 7, 8, 4, 9, 0, 1, 4, 4, 9, 8, 7, 9, 9, 5, 0, 1, 3, 5, 6, 8, 7, 9, 9, 9, 6, 1, 3, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 3, 9, 8, 7, 8, 8, 9, 0, 1, 8, 3, 9, 8, 7, 9, 9, 9, 0, 1, 3, 9],
  demands := [(0, 1), (0, 2), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8), (7, 9)],
  weights := [25, 49, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(67, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0562_valid : lpqSparseCertificateCheck lpqOrder10Cert0562 = true := by
  decide +kernel

theorem lpqOrder10Cert0562_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0562 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0562_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0562.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0562 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0562 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0562 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0562 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0562 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0562 lpqOrder10Cert0562_semantic_valid) s

theorem lpqOrder10Cert0562_real_primal_bound (x : Fin lpqOrder10Cert0562.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0562 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0562 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0562 lpqOrder10Cert0562_valid x h

def lpqOrder10Cert0563 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1711,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 3, 4, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 8, 8, 9, 0, 2, 1, 1, 9, 8, 7, 3, 8, 9, 0, 1, 3, 3, 9, 8, 7, 8, 4, 9, 0, 1, 4, 4, 9, 9, 7, 9, 9, 5, 0, 1, 1, 5, 6, 9, 7, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 1, 9, 8, 7, 8, 8, 9, 0, 1, 8, 1, 9, 9, 7, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0563_valid : lpqSparseCertificateCheck lpqOrder10Cert0563 = true := by
  decide +kernel

theorem lpqOrder10Cert0563_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0563 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0563_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0563.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0563 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0563 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0563 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0563 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0563 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0563 lpqOrder10Cert0563_semantic_valid) s

theorem lpqOrder10Cert0563_real_primal_bound (x : Fin lpqOrder10Cert0563.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0563 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0563 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0563 lpqOrder10Cert0563_valid x h

def lpqOrder10Cert0564 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1713,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 2, 1, 3, 3, 1, 4, 0, 2, 2, 2, 4, 5, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 5, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 3, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 2, 3, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 2, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 9, 0, 1, 3, 3, 9, 8, 9, 8, 4, 9, 0, 1, 4, 4, 9, 7, 9, 9, 9, 5, 0, 2, 3, 5, 6, 7, 9, 9, 9, 9, 6, 2, 3, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 2, 9, 8, 7, 8, 8, 9, 0, 1, 8, 3, 9, 7, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 1), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0564_valid : lpqSparseCertificateCheck lpqOrder10Cert0564 = true := by
  decide +kernel

theorem lpqOrder10Cert0564_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0564 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0564_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0564.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0564 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0564 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0564 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0564 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0564 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0564 lpqOrder10Cert0564_semantic_valid) s

theorem lpqOrder10Cert0564_real_primal_bound (x : Fin lpqOrder10Cert0564.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0564 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0564 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0564 lpqOrder10Cert0564_valid x h

def lpqOrder10Cert0565 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1715,
  edges := [(0, 6), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 3, 1, 3, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 9, 0, 1, 3, 3, 9, 8, 9, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 9, 9, 9, 9, 9, 6, 1, 1, 0, 9, 7, 7, 8, 8, 9, 0, 7, 1, 1, 9, 8, 7, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0565_valid : lpqSparseCertificateCheck lpqOrder10Cert0565 = true := by
  decide +kernel

theorem lpqOrder10Cert0565_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0565 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0565_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0565.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0565 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0565 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0565 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0565 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0565 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0565 lpqOrder10Cert0565_semantic_valid) s

theorem lpqOrder10Cert0565_real_primal_bound (x : Fin lpqOrder10Cert0565.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0565 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0565 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0565 lpqOrder10Cert0565_valid x h

def lpqOrder10Cert0566 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1718,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 1, 3, 1, 2, 0, 4, 6, 6, 4, 3, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 4, 6, 2, 0, 2, 4, 5, 5, 1, 3, 4, 6, 2, 2, 0, 4, 5, 5, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 5, 5, 3, 0, 2, 4, 2, 1, 1, 3, 5, 5, 3, 2, 0, 4, 2, 3, 5, 1, 1, 1, 3, 4, 4, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 8, 8, 9, 0, 0, 2, 0, 7, 1, 9, 8, 8, 9, 0, 1, 2, 0, 9, 7, 2, 8, 8, 9, 0, 0, 2, 2, 9, 7, 8, 3, 8, 9, 0, 0, 3, 2, 9, 7, 8, 8, 4, 9, 0, 0, 4, 2, 9, 7, 9, 8, 8, 5, 0, 0, 2, 5, 6, 7, 9, 8, 8, 9, 6, 0, 2, 0, 7, 7, 9, 8, 8, 9, 0, 7, 2, 0, 9, 7, 8, 8, 8, 9, 0, 0, 8, 2, 9, 7, 9, 8, 8, 9, 0, 0, 2, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (142, ((49 : ℚ) / (2 : ℚ))), (414, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0566_valid : lpqSparseCertificateCheck lpqOrder10Cert0566 = true := by
  decide +kernel

theorem lpqOrder10Cert0566_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0566 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0566_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0566.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0566 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0566 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0566 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0566 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0566 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0566 lpqOrder10Cert0566_semantic_valid) s

theorem lpqOrder10Cert0566_real_primal_bound (x : Fin lpqOrder10Cert0566.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0566 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0566 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0566 lpqOrder10Cert0566_valid x h

def lpqOrder10Cert0567 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1724,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 3, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 4, 3, 3, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 0, 7, 1, 8, 8, 8, 9, 0, 1, 0, 0, 8, 7, 2, 8, 8, 9, 0, 0, 2, 2, 8, 7, 8, 3, 8, 9, 0, 0, 3, 0, 8, 7, 8, 8, 4, 9, 0, 0, 4, 0, 9, 7, 9, 8, 8, 5, 0, 0, 0, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 7, 8, 8, 8, 9, 0, 0, 8, 0, 9, 7, 9, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0567_valid : lpqSparseCertificateCheck lpqOrder10Cert0567 = true := by
  decide +kernel

theorem lpqOrder10Cert0567_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0567 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0567_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0567.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0567 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0567 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0567 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0567 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0567 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0567 lpqOrder10Cert0567_semantic_valid) s

theorem lpqOrder10Cert0567_real_primal_bound (x : Fin lpqOrder10Cert0567.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0567 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0567 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0567 lpqOrder10Cert0567_valid x h

def lpqOrder10Cert0568 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1729,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 9, 0, 1, 0, 0, 8, 1, 7, 8, 9, 9, 0, 1, 1, 1, 8, 7, 2, 8, 9, 9, 0, 2, 2, 1, 8, 8, 8, 3, 9, 9, 0, 1, 3, 0, 9, 9, 8, 8, 4, 9, 0, 1, 0, 4, 9, 9, 8, 8, 9, 5, 0, 1, 0, 5, 6, 8, 8, 8, 9, 9, 6, 1, 0, 0, 8, 7, 7, 8, 9, 9, 0, 7, 1, 1, 8, 8, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 8, 8, 9, 9, 0, 1, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0568_valid : lpqSparseCertificateCheck lpqOrder10Cert0568 = true := by
  decide +kernel

theorem lpqOrder10Cert0568_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0568 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0568_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0568.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0568 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0568 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0568 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0568 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0568 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0568 lpqOrder10Cert0568_semantic_valid) s

theorem lpqOrder10Cert0568_real_primal_bound (x : Fin lpqOrder10Cert0568.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0568 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0568 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0568 lpqOrder10Cert0568_valid x h

def lpqOrder10Cert0569 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1730,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 1, 1, 8, 8, 7, 3, 8, 9, 0, 1, 3, 3, 8, 8, 7, 8, 4, 9, 0, 1, 4, 0, 9, 9, 7, 9, 8, 5, 0, 1, 0, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 7, 8, 8, 9, 0, 1, 8, 0, 9, 9, 7, 9, 8, 9, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0569_valid : lpqSparseCertificateCheck lpqOrder10Cert0569 = true := by
  decide +kernel

theorem lpqOrder10Cert0569_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0569 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0569_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0569.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0569 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0569 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0569 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0569 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0569 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0569 lpqOrder10Cert0569_semantic_valid) s

theorem lpqOrder10Cert0569_real_primal_bound (x : Fin lpqOrder10Cert0569.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0569 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0569 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0569 lpqOrder10Cert0569_valid x h

def lpqOrder10Cert0570 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1731,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 2, 9, 7, 2, 9, 8, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 9, 0, 1, 3, 3, 8, 8, 9, 8, 4, 9, 0, 1, 4, 0, 9, 8, 9, 9, 8, 5, 0, 2, 0, 5, 6, 8, 9, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 2, 8, 8, 9, 8, 8, 9, 0, 1, 8, 0, 9, 8, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(1, 5), (2, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (67, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0570_valid : lpqSparseCertificateCheck lpqOrder10Cert0570 = true := by
  decide +kernel

theorem lpqOrder10Cert0570_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0570 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0570_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0570.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0570 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0570 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0570 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0570 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0570 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0570 lpqOrder10Cert0570_semantic_valid) s

theorem lpqOrder10Cert0570_real_primal_bound (x : Fin lpqOrder10Cert0570.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0570 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0570 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0570 lpqOrder10Cert0570_valid x h

def lpqOrder10Cert0571 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1732,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 9, 8, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 9, 0, 1, 3, 3, 8, 8, 9, 8, 4, 9, 0, 1, 4, 0, 9, 9, 9, 9, 8, 5, 0, 1, 0, 5, 6, 8, 9, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 9, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 8, 9, 0, 1, 0, 9],
  demands := [(2, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0571_valid : lpqSparseCertificateCheck lpqOrder10Cert0571 = true := by
  decide +kernel

theorem lpqOrder10Cert0571_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0571 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0571_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0571.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0571 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0571 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0571 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0571 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0571 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0571 lpqOrder10Cert0571_semantic_valid) s

theorem lpqOrder10Cert0571_real_primal_bound (x : Fin lpqOrder10Cert0571.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0571 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0571 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0571 lpqOrder10Cert0571_valid x h

def lpqOrder10Cert0572 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1733,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 4, 4, 4, 5, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 5, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 8, 8, 9, 0, 2, 1, 1, 8, 8, 7, 3, 8, 9, 0, 1, 3, 3, 8, 8, 7, 8, 4, 9, 0, 1, 4, 4, 9, 9, 7, 9, 9, 5, 0, 1, 0, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 7, 8, 8, 9, 0, 1, 8, 0, 9, 9, 7, 9, 9, 9, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0572_valid : lpqSparseCertificateCheck lpqOrder10Cert0572 = true := by
  decide +kernel

theorem lpqOrder10Cert0572_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0572 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0572_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0572.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0572 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0572 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0572 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0572 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0572 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0572 lpqOrder10Cert0572_semantic_valid) s

theorem lpqOrder10Cert0572_real_primal_bound (x : Fin lpqOrder10Cert0572.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0572 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0572 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0572 lpqOrder10Cert0572_valid x h

def lpqOrder10Cert0573 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1734,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 2, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 9, 0, 1, 3, 3, 8, 8, 9, 8, 4, 9, 0, 1, 4, 4, 9, 8, 9, 9, 9, 5, 0, 2, 0, 5, 6, 8, 9, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 2, 8, 8, 9, 8, 8, 9, 0, 1, 8, 0, 9, 8, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0573_valid : lpqSparseCertificateCheck lpqOrder10Cert0573 = true := by
  decide +kernel

theorem lpqOrder10Cert0573_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0573 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0573_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0573.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0573 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0573 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0573 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0573 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0573 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0573 lpqOrder10Cert0573_semantic_valid) s

theorem lpqOrder10Cert0573_real_primal_bound (x : Fin lpqOrder10Cert0573.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0573 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0573 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0573 lpqOrder10Cert0573_valid x h

def lpqOrder10Cert0574 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1735,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 3, 3, 5, 0, 4, 2, 4, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 9, 0, 1, 0, 1, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 8, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 9, 0, 1, 3, 3, 8, 8, 9, 8, 4, 9, 0, 1, 4, 4, 8, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 8, 7, 8, 8, 9, 6, 1, 0, 1, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 7, 8, 8, 9, 0, 1, 8, 1, 8, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0574_valid : lpqSparseCertificateCheck lpqOrder10Cert0574 = true := by
  decide +kernel

theorem lpqOrder10Cert0574_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0574 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0574_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0574.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0574 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0574 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0574 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0574 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0574 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0574 lpqOrder10Cert0574_semantic_valid) s

theorem lpqOrder10Cert0574_real_primal_bound (x : Fin lpqOrder10Cert0574.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0574 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0574 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0574 lpqOrder10Cert0574_valid x h

def lpqOrder10Cert0575 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1736,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 1, 3, 3, 3, 4, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 9, 0, 1, 0, 0, 8, 1, 7, 8, 8, 9, 0, 1, 1, 1, 9, 7, 2, 9, 9, 9, 0, 2, 1, 2, 8, 8, 9, 3, 8, 9, 0, 1, 3, 3, 8, 8, 9, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 9, 8, 8, 9, 6, 1, 0, 0, 8, 7, 7, 8, 8, 9, 0, 7, 1, 1, 8, 8, 9, 8, 8, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0575_valid : lpqSparseCertificateCheck lpqOrder10Cert0575 = true := by
  decide +kernel

theorem lpqOrder10Cert0575_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0575 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0575_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0575.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0575 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0575 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0575 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0575 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0575 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0575 lpqOrder10Cert0575_semantic_valid) s

theorem lpqOrder10Cert0575_real_primal_bound (x : Fin lpqOrder10Cert0575.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0575 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0575 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0575 lpqOrder10Cert0575_valid x h

end Erdos23
