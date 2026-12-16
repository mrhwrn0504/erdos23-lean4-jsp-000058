module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1488 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3951,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 8, 7, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 0, 2, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 7, 8, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 3), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1488_valid : lpqSparseCertificateCheck lpqOrder10Cert1488 = true := by
  decide +kernel

theorem lpqOrder10Cert1488_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1488 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1488_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1488.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1488 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1488 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1488 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1488 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1488 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1488 lpqOrder10Cert1488_semantic_valid) s

theorem lpqOrder10Cert1488_real_primal_bound (x : Fin lpqOrder10Cert1488.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1488 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1488 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1488 lpqOrder10Cert1488_valid x h

def lpqOrder10Cert1489 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3952,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 4, 3, 1, 3, 1, 2, 4, 2, 0, 2, 4, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 4, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 5, 2, 0, 4, 2, 3, 1, 3, 3, 1, 1, 2, 4, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 2, 6, 1, 7, 7, 8, 8, 1, 0, 1, 4, 7, 6, 2, 7, 9, 8, 0, 2, 4, 2, 7, 6, 7, 3, 9, 8, 0, 3, 4, 3, 6, 8, 9, 9, 4, 8, 1, 2, 4, 4, 6, 8, 9, 9, 8, 5, 1, 0, 5, 4, 6, 6, 7, 7, 8, 8, 6, 0, 1, 2, 7, 6, 7, 7, 9, 8, 0, 7, 1, 2, 6, 8, 9, 9, 8, 8, 1, 0, 8, 4, 7, 8, 9, 9, 9, 8, 0, 2, 4, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 5), (3, 5), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1489_valid : lpqSparseCertificateCheck lpqOrder10Cert1489 = true := by
  decide +kernel

theorem lpqOrder10Cert1489_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1489 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1489_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1489.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1489 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1489 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1489 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1489 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1489 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1489 lpqOrder10Cert1489_semantic_valid) s

theorem lpqOrder10Cert1489_real_primal_bound (x : Fin lpqOrder10Cert1489.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1489 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1489 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1489 lpqOrder10Cert1489_valid x h

def lpqOrder10Cert1490 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3953,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 0, 1, 4, 7, 6, 2, 7, 9, 9, 0, 2, 0, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 2, 8, 8, 9, 7, 4, 8, 0, 0, 4, 4, 8, 8, 9, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 7, 7, 8, 8, 0, 0, 8, 4, 7, 8, 9, 7, 9, 9, 0, 2, 4, 9],
  demands := [(1, 2), (1, 3), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1490_valid : lpqSparseCertificateCheck lpqOrder10Cert1490 = true := by
  decide +kernel

theorem lpqOrder10Cert1490_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1490 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1490_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1490.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1490 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1490 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1490 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1490 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1490 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1490 lpqOrder10Cert1490_semantic_valid) s

theorem lpqOrder10Cert1490_real_primal_bound (x : Fin lpqOrder10Cert1490.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1490 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1490 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1490 lpqOrder10Cert1490_valid x h

def lpqOrder10Cert1491 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3954,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 5, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 0, 0, 2, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 2, 8, 6, 8, 7, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 7, 6, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1491_valid : lpqSparseCertificateCheck lpqOrder10Cert1491 = true := by
  decide +kernel

theorem lpqOrder10Cert1491_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1491 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1491_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1491.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1491 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1491 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1491 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1491 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1491 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1491 lpqOrder10Cert1491_semantic_valid) s

theorem lpqOrder10Cert1491_real_primal_bound (x : Fin lpqOrder10Cert1491.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1491 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1491 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1491 lpqOrder10Cert1491_valid x h

def lpqOrder10Cert1492 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3955,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 4, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 2, 6, 1, 8, 7, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 2, 2, 6, 8, 8, 7, 4, 8, 1, 2, 4, 4, 6, 8, 8, 7, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 2, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 6, 8, 8, 7, 8, 8, 1, 2, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 3), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(411, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1492_valid : lpqSparseCertificateCheck lpqOrder10Cert1492 = true := by
  decide +kernel

theorem lpqOrder10Cert1492_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1492 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1492_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1492.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1492 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1492 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1492 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1492 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1492 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1492 lpqOrder10Cert1492_semantic_valid) s

theorem lpqOrder10Cert1492_real_primal_bound (x : Fin lpqOrder10Cert1492.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1492 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1492 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1492 lpqOrder10Cert1492_valid x h

def lpqOrder10Cert1493 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3956,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 8, 7, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 2, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(1, 3), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1493_valid : lpqSparseCertificateCheck lpqOrder10Cert1493 = true := by
  decide +kernel

theorem lpqOrder10Cert1493_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1493 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1493_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1493.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1493 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1493 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1493 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1493 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1493 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1493 lpqOrder10Cert1493_semantic_valid) s

theorem lpqOrder10Cert1493_real_primal_bound (x : Fin lpqOrder10Cert1493.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1493 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1493 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1493 lpqOrder10Cert1493_valid x h

def lpqOrder10Cert1494 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3957,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 4, 2, 4, 0, 2, 5, 3, 3, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 2, 6, 1, 8, 8, 9, 9, 1, 0, 1, 2, 7, 8, 2, 7, 9, 9, 0, 2, 2, 2, 7, 8, 7, 3, 9, 9, 0, 3, 3, 2, 7, 8, 9, 7, 4, 9, 0, 2, 2, 4, 7, 8, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 2, 7, 6, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1494_valid : lpqSparseCertificateCheck lpqOrder10Cert1494 = true := by
  decide +kernel

theorem lpqOrder10Cert1494_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1494 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1494_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1494.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1494 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1494 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1494 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1494 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1494 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1494 lpqOrder10Cert1494_semantic_valid) s

theorem lpqOrder10Cert1494_real_primal_bound (x : Fin lpqOrder10Cert1494.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1494 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1494 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1494 lpqOrder10Cert1494_valid x h

def lpqOrder10Cert1495 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3958,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 3, 6, 1, 8, 7, 8, 9, 1, 0, 1, 4, 7, 8, 2, 7, 8, 9, 0, 2, 2, 3, 7, 6, 7, 3, 9, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 9, 1, 2, 4, 4, 7, 8, 7, 9, 9, 5, 0, 3, 4, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 3, 7, 6, 7, 7, 8, 9, 0, 7, 2, 3, 6, 8, 8, 7, 8, 9, 1, 2, 8, 4, 7, 8, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 4), (0, 5), (1, 3), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1495_valid : lpqSparseCertificateCheck lpqOrder10Cert1495 = true := by
  decide +kernel

theorem lpqOrder10Cert1495_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1495 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1495_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1495.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1495 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1495 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1495 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1495 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1495 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1495 lpqOrder10Cert1495_semantic_valid) s

theorem lpqOrder10Cert1495_real_primal_bound (x : Fin lpqOrder10Cert1495.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1495 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1495 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1495 lpqOrder10Cert1495_valid x h

def lpqOrder10Cert1496 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3959,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 3, 6, 1, 8, 7, 8, 9, 1, 0, 1, 4, 7, 8, 2, 7, 8, 9, 0, 2, 2, 3, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 7, 8, 7, 9, 9, 5, 0, 3, 4, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 3, 7, 6, 7, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 7, 8, 9, 0, 0, 8, 4, 7, 8, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 5), (1, 3), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1496_valid : lpqSparseCertificateCheck lpqOrder10Cert1496 = true := by
  decide +kernel

theorem lpqOrder10Cert1496_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1496 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1496_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1496.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1496 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1496 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1496 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1496 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1496 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1496 lpqOrder10Cert1496_semantic_valid) s

theorem lpqOrder10Cert1496_real_primal_bound (x : Fin lpqOrder10Cert1496.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1496 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1496 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1496 lpqOrder10Cert1496_valid x h

def lpqOrder10Cert1497 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3960,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 4, 4, 6, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 6, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 7, 7, 8, 9, 1, 0, 0, 2, 7, 6, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 2, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 7, 6, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 7, 6, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1497_valid : lpqSparseCertificateCheck lpqOrder10Cert1497 = true := by
  decide +kernel

theorem lpqOrder10Cert1497_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1497 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1497_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1497.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1497 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1497 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1497 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1497 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1497 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1497 lpqOrder10Cert1497_semantic_valid) s

theorem lpqOrder10Cert1497_real_primal_bound (x : Fin lpqOrder10Cert1497.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1497 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1497 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1497 lpqOrder10Cert1497_valid x h

def lpqOrder10Cert1498 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3961,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 2, 6, 1, 8, 8, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 2, 6, 8, 8, 8, 4, 9, 1, 2, 4, 4, 7, 8, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 2, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1498_valid : lpqSparseCertificateCheck lpqOrder10Cert1498 = true := by
  decide +kernel

theorem lpqOrder10Cert1498_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1498 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1498_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1498.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1498 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1498 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1498 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1498 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1498 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1498 lpqOrder10Cert1498_semantic_valid) s

theorem lpqOrder10Cert1498_real_primal_bound (x : Fin lpqOrder10Cert1498.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1498 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1498 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1498 lpqOrder10Cert1498_valid x h

def lpqOrder10Cert1499 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3962,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 8, 8, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 2, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 8, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1499_valid : lpqSparseCertificateCheck lpqOrder10Cert1499 = true := by
  decide +kernel

theorem lpqOrder10Cert1499_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1499 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1499_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1499.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1499 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1499 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1499 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1499 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1499 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1499 lpqOrder10Cert1499_semantic_valid) s

theorem lpqOrder10Cert1499_real_primal_bound (x : Fin lpqOrder10Cert1499.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1499 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1499 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1499 lpqOrder10Cert1499_valid x h

def lpqOrder10Cert1500 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3963,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 5, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 3, 6, 1, 7, 7, 8, 8, 1, 0, 0, 3, 7, 6, 2, 7, 8, 8, 0, 2, 2, 3, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 3, 7, 6, 7, 7, 8, 8, 0, 7, 0, 3, 8, 6, 8, 7, 8, 8, 0, 0, 8, 4, 7, 6, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1500_valid : lpqSparseCertificateCheck lpqOrder10Cert1500 = true := by
  decide +kernel

theorem lpqOrder10Cert1500_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1500 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1500_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1500.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1500 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1500 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1500 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1500 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1500 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1500 lpqOrder10Cert1500_semantic_valid) s

theorem lpqOrder10Cert1500_real_primal_bound (x : Fin lpqOrder10Cert1500.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1500 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1500 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1500 lpqOrder10Cert1500_valid x h

def lpqOrder10Cert1501 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3964,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 3, 6, 1, 8, 7, 8, 8, 1, 0, 1, 4, 7, 8, 2, 7, 8, 8, 0, 2, 2, 3, 7, 6, 7, 3, 9, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 8, 1, 2, 4, 4, 6, 8, 8, 9, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 3, 7, 6, 7, 7, 8, 8, 0, 7, 2, 3, 6, 8, 8, 7, 8, 8, 1, 2, 8, 4, 7, 8, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 4), (0, 5), (1, 3), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1501_valid : lpqSparseCertificateCheck lpqOrder10Cert1501 = true := by
  decide +kernel

theorem lpqOrder10Cert1501_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1501 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1501_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1501.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1501 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1501 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1501 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1501 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1501 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1501 lpqOrder10Cert1501_semantic_valid) s

theorem lpqOrder10Cert1501_real_primal_bound (x : Fin lpqOrder10Cert1501.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1501 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1501 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1501 lpqOrder10Cert1501_valid x h

def lpqOrder10Cert1502 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3965,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 3, 6, 1, 8, 7, 8, 8, 1, 0, 1, 4, 7, 8, 2, 7, 8, 8, 0, 2, 2, 3, 7, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 3, 7, 6, 7, 7, 8, 8, 0, 7, 0, 3, 8, 8, 8, 7, 8, 8, 0, 0, 8, 4, 7, 8, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(1, 3), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1502_valid : lpqSparseCertificateCheck lpqOrder10Cert1502 = true := by
  decide +kernel

theorem lpqOrder10Cert1502_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1502 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1502_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1502.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1502 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1502 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1502 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1502 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1502 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1502 lpqOrder10Cert1502_semantic_valid) s

theorem lpqOrder10Cert1502_real_primal_bound (x : Fin lpqOrder10Cert1502.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1502 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1502 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1502 lpqOrder10Cert1502_valid x h

def lpqOrder10Cert1503 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3966,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 4, 4, 6, 6, 1, 3, 5, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 4, 6, 2, 2, 0, 2, 5, 3, 1, 1, 4, 6, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 5, 5, 0, 2, 4, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 3, 5, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 2, 2, 6, 1, 7, 7, 8, 8, 1, 0, 2, 2, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 2, 7, 6, 8, 8, 4, 8, 0, 2, 4, 4, 7, 6, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 2, 2, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 7, 6, 8, 8, 8, 8, 0, 2, 8, 2, 7, 6, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1503_valid : lpqSparseCertificateCheck lpqOrder10Cert1503 = true := by
  decide +kernel

theorem lpqOrder10Cert1503_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1503 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1503_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1503.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1503 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1503 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1503 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1503 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1503 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1503 lpqOrder10Cert1503_semantic_valid) s

theorem lpqOrder10Cert1503_real_primal_bound (x : Fin lpqOrder10Cert1503.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1503 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1503 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1503 lpqOrder10Cert1503_valid x h

def lpqOrder10Cert1504 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3967,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 5, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 0, 0, 2, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 2, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 7, 6, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1504_valid : lpqSparseCertificateCheck lpqOrder10Cert1504 = true := by
  decide +kernel

theorem lpqOrder10Cert1504_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1504 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1504_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1504.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1504 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1504 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1504 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1504 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1504 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1504 lpqOrder10Cert1504_semantic_valid) s

theorem lpqOrder10Cert1504_real_primal_bound (x : Fin lpqOrder10Cert1504.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1504 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1504 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1504 lpqOrder10Cert1504_valid x h

def lpqOrder10Cert1505 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3968,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 2, 6, 1, 8, 8, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 2, 6, 8, 8, 8, 4, 8, 1, 2, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 1, 2, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 6, 8, 8, 8, 8, 8, 1, 2, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1505_valid : lpqSparseCertificateCheck lpqOrder10Cert1505 = true := by
  decide +kernel

theorem lpqOrder10Cert1505_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1505 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1505_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1505.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1505 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1505 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1505 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1505 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1505 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1505 lpqOrder10Cert1505_semantic_valid) s

theorem lpqOrder10Cert1505_real_primal_bound (x : Fin lpqOrder10Cert1505.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1505 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1505 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1505 lpqOrder10Cert1505_valid x h

def lpqOrder10Cert1506 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3969,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 8, 8, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 2, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1506_valid : lpqSparseCertificateCheck lpqOrder10Cert1506 = true := by
  decide +kernel

theorem lpqOrder10Cert1506_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1506 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1506_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1506.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1506 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1506 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1506 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1506 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1506 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1506 lpqOrder10Cert1506_semantic_valid) s

theorem lpqOrder10Cert1506_real_primal_bound (x : Fin lpqOrder10Cert1506.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1506 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1506 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1506 lpqOrder10Cert1506_valid x h

def lpqOrder10Cert1507 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3978,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 7, 7, 8, 9, 1, 1, 1, 2, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 2, 7, 7, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 7, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (3, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1507_valid : lpqSparseCertificateCheck lpqOrder10Cert1507 = true := by
  decide +kernel

theorem lpqOrder10Cert1507_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1507 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1507_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1507.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1507 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1507 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1507 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1507 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1507 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1507 lpqOrder10Cert1507_semantic_valid) s

theorem lpqOrder10Cert1507_real_primal_bound (x : Fin lpqOrder10Cert1507.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1507 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1507 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1507 lpqOrder10Cert1507_valid x h

def lpqOrder10Cert1508 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3979,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 1, 2, 7, 7, 2, 7, 9, 8, 0, 2, 0, 2, 7, 7, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 7, 7, 8, 5, 0, 0, 5, 4, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 7, 7, 8, 8, 0, 0, 8, 4, 7, 7, 9, 9, 9, 8, 0, 2, 4, 9],
  demands := [(2, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1508_valid : lpqSparseCertificateCheck lpqOrder10Cert1508 = true := by
  decide +kernel

theorem lpqOrder10Cert1508_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1508 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1508_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1508.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1508 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1508 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1508 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1508 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1508 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1508 lpqOrder10Cert1508_semantic_valid) s

theorem lpqOrder10Cert1508_real_primal_bound (x : Fin lpqOrder10Cert1508.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1508 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1508 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1508 lpqOrder10Cert1508_valid x h

def lpqOrder10Cert1509 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3980,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 9, 8, 8, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 9, 0, 2, 2, 2, 8, 9, 7, 3, 7, 9, 0, 3, 3, 2, 8, 9, 7, 7, 4, 9, 0, 4, 4, 2, 9, 9, 9, 8, 8, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 9, 8, 8, 9, 0, 2, 0, 9],
  demands := [(1, 3), (1, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1509_valid : lpqSparseCertificateCheck lpqOrder10Cert1509 = true := by
  decide +kernel

theorem lpqOrder10Cert1509_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1509 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1509_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1509.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1509 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1509 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1509 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1509 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1509 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1509 lpqOrder10Cert1509_semantic_valid) s

theorem lpqOrder10Cert1509_real_primal_bound (x : Fin lpqOrder10Cert1509.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1509 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1509 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1509 lpqOrder10Cert1509_valid x h

def lpqOrder10Cert1510 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3981,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 1, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 0, 2, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 7, 7, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1510_valid : lpqSparseCertificateCheck lpqOrder10Cert1510 = true := by
  decide +kernel

theorem lpqOrder10Cert1510_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1510 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1510_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1510.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1510 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1510 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1510 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1510 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1510 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1510 lpqOrder10Cert1510_semantic_valid) s

theorem lpqOrder10Cert1510_real_primal_bound (x : Fin lpqOrder10Cert1510.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1510 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1510 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1510 lpqOrder10Cert1510_valid x h

def lpqOrder10Cert1511 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3982,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 4, 2, 4, 0, 2, 5, 3, 3, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 2, 6, 1, 7, 7, 9, 9, 1, 1, 1, 2, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 2, 7, 7, 9, 7, 4, 9, 0, 2, 2, 4, 7, 7, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 2, 7, 7, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 7, 7, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1511_valid : lpqSparseCertificateCheck lpqOrder10Cert1511 = true := by
  decide +kernel

theorem lpqOrder10Cert1511_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1511 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1511_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1511.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1511 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1511 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1511 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1511 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1511 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1511 lpqOrder10Cert1511_semantic_valid) s

theorem lpqOrder10Cert1511_real_primal_bound (x : Fin lpqOrder10Cert1511.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1511 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1511 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1511 lpqOrder10Cert1511_valid x h

def lpqOrder10Cert1512 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3983,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 3, 6, 1, 7, 7, 8, 9, 1, 1, 1, 3, 7, 7, 2, 7, 8, 9, 0, 2, 2, 3, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 7, 7, 7, 9, 9, 5, 0, 3, 4, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 3, 7, 7, 7, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 7, 8, 9, 0, 0, 8, 4, 7, 7, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1512_valid : lpqSparseCertificateCheck lpqOrder10Cert1512 = true := by
  decide +kernel

theorem lpqOrder10Cert1512_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1512 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1512_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1512.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1512 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1512 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1512 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1512 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1512 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1512 lpqOrder10Cert1512_semantic_valid) s

theorem lpqOrder10Cert1512_real_primal_bound (x : Fin lpqOrder10Cert1512.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1512 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1512 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1512 lpqOrder10Cert1512_valid x h

def lpqOrder10Cert1513 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3984,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 7, 8, 0, 2, 0, 0, 6, 1, 8, 9, 7, 8, 1, 2, 1, 0, 8, 8, 2, 7, 7, 8, 0, 2, 2, 2, 9, 8, 7, 3, 7, 9, 0, 3, 2, 3, 8, 8, 7, 7, 4, 8, 0, 4, 2, 2, 8, 8, 8, 9, 7, 5, 0, 2, 5, 5, 6, 6, 8, 9, 7, 8, 6, 2, 0, 0, 8, 8, 7, 7, 7, 8, 0, 7, 2, 2, 8, 8, 8, 9, 7, 8, 0, 2, 8, 0, 9, 6, 9, 9, 7, 9, 0, 2, 0, 9],
  demands := [(0, 4), (1, 3), (1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(76, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1513_valid : lpqSparseCertificateCheck lpqOrder10Cert1513 = true := by
  decide +kernel

theorem lpqOrder10Cert1513_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1513 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1513_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1513.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1513 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1513 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1513 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1513 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1513 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1513 lpqOrder10Cert1513_semantic_valid) s

theorem lpqOrder10Cert1513_real_primal_bound (x : Fin lpqOrder10Cert1513.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1513 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1513 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1513 lpqOrder10Cert1513_valid x h

def lpqOrder10Cert1514 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3985,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 7, 7, 8, 9, 1, 1, 1, 2, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 2, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 7, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 7, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1514_valid : lpqSparseCertificateCheck lpqOrder10Cert1514 = true := by
  decide +kernel

theorem lpqOrder10Cert1514_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1514 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1514_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1514.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1514 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1514 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1514 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1514 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1514 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1514 lpqOrder10Cert1514_semantic_valid) s

theorem lpqOrder10Cert1514_real_primal_bound (x : Fin lpqOrder10Cert1514.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1514 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1514 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1514 lpqOrder10Cert1514_valid x h

def lpqOrder10Cert1515 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3986,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 9, 8, 0, 2, 0, 0, 6, 1, 8, 9, 9, 8, 1, 2, 1, 0, 8, 8, 2, 7, 7, 8, 0, 2, 2, 3, 9, 8, 7, 3, 7, 9, 0, 3, 2, 3, 9, 8, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 8, 9, 9, 5, 0, 2, 5, 5, 6, 6, 8, 9, 9, 8, 6, 2, 0, 0, 8, 8, 7, 7, 7, 8, 0, 7, 2, 3, 8, 8, 8, 9, 9, 8, 0, 2, 8, 0, 9, 6, 8, 9, 9, 9, 0, 3, 0, 9],
  demands := [(1, 3), (1, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1515_valid : lpqSparseCertificateCheck lpqOrder10Cert1515 = true := by
  decide +kernel

theorem lpqOrder10Cert1515_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1515 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1515_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1515.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1515 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1515 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1515 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1515 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1515 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1515 lpqOrder10Cert1515_semantic_valid) s

theorem lpqOrder10Cert1515_real_primal_bound (x : Fin lpqOrder10Cert1515.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1515 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1515 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1515 lpqOrder10Cert1515_valid x h

def lpqOrder10Cert1516 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3987,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 3, 6, 1, 7, 7, 8, 8, 1, 1, 1, 3, 7, 7, 2, 7, 8, 8, 0, 2, 2, 3, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 3, 7, 7, 7, 7, 8, 8, 0, 7, 0, 3, 8, 8, 8, 7, 8, 8, 0, 0, 8, 4, 7, 7, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1516_valid : lpqSparseCertificateCheck lpqOrder10Cert1516 = true := by
  decide +kernel

theorem lpqOrder10Cert1516_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1516 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1516_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1516.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1516 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1516 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1516 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1516 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1516 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1516 lpqOrder10Cert1516_semantic_valid) s

theorem lpqOrder10Cert1516_real_primal_bound (x : Fin lpqOrder10Cert1516.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1516 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1516 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1516 lpqOrder10Cert1516_valid x h

def lpqOrder10Cert1517 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3988,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 1, 3, 2, 0, 2, 4, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 2, 5, 1, 3, 1, 4, 4, 2, 2, 0, 2, 5, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 5, 3, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 7, 8, 0, 2, 0, 2, 6, 1, 8, 7, 7, 8, 1, 2, 1, 2, 8, 8, 2, 7, 7, 8, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 2, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 8, 9, 9, 5, 0, 2, 5, 5, 6, 6, 8, 7, 7, 8, 6, 2, 0, 2, 8, 8, 7, 7, 7, 8, 0, 7, 2, 2, 8, 8, 8, 7, 7, 8, 0, 2, 8, 2, 8, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1517_valid : lpqSparseCertificateCheck lpqOrder10Cert1517 = true := by
  decide +kernel

theorem lpqOrder10Cert1517_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1517 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1517_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1517.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1517 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1517 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1517 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1517 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1517 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1517 lpqOrder10Cert1517_semantic_valid) s

theorem lpqOrder10Cert1517_real_primal_bound (x : Fin lpqOrder10Cert1517.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1517 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1517 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1517 lpqOrder10Cert1517_valid x h

def lpqOrder10Cert1518 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3989,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 0, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 2, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1518_valid : lpqSparseCertificateCheck lpqOrder10Cert1518 = true := by
  decide +kernel

theorem lpqOrder10Cert1518_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1518 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1518_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1518.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1518 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1518 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1518 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1518 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1518 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1518 lpqOrder10Cert1518_semantic_valid) s

theorem lpqOrder10Cert1518_real_primal_bound (x : Fin lpqOrder10Cert1518.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1518 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1518 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1518 lpqOrder10Cert1518_valid x h

def lpqOrder10Cert1519 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3990,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 1, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 2, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1519_valid : lpqSparseCertificateCheck lpqOrder10Cert1519 = true := by
  decide +kernel

theorem lpqOrder10Cert1519_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1519 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1519_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1519.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1519 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1519 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1519 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1519 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1519 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1519 lpqOrder10Cert1519_semantic_valid) s

theorem lpqOrder10Cert1519_real_primal_bound (x : Fin lpqOrder10Cert1519.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1519 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1519 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1519 lpqOrder10Cert1519_valid x h

def lpqOrder10Cert1520 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3993,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 9, 0, 2, 0, 2, 6, 1, 8, 8, 7, 9, 1, 2, 1, 2, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 2, 8, 8, 9, 9, 7, 5, 0, 2, 2, 5, 6, 6, 8, 8, 7, 9, 6, 2, 0, 2, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 7, 9, 0, 2, 8, 2, 8, 8, 9, 9, 7, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1520_valid : lpqSparseCertificateCheck lpqOrder10Cert1520 = true := by
  decide +kernel

theorem lpqOrder10Cert1520_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1520 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1520_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1520.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1520 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1520 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1520 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1520 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1520 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1520 lpqOrder10Cert1520_semantic_valid) s

theorem lpqOrder10Cert1520_real_primal_bound (x : Fin lpqOrder10Cert1520.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1520 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1520 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1520 lpqOrder10Cert1520_valid x h

def lpqOrder10Cert1521 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3994,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 6, 1, 3, 1, 5, 2, 0, 2, 4, 4, 6, 1, 3, 1, 5, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 4, 2, 0, 2, 2, 5, 1, 3, 1, 4, 4, 2, 2, 0, 2, 5, 1, 3, 1, 6, 6, 4, 2, 2, 0, 7, 3, 5, 1, 1, 1, 3, 5, 5, 7, 0, 4, 2, 6, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 5, 2, 2, 0, 4, 5, 5, 3, 1, 1, 1, 6, 2, 4, 0],
  parents := [0, 6, 8, 7, 7, 9, 0, 2, 0, 3, 6, 1, 8, 7, 7, 9, 1, 2, 1, 3, 8, 8, 2, 7, 7, 9, 0, 2, 2, 3, 8, 8, 7, 3, 7, 9, 0, 3, 2, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 7, 9, 9, 5, 0, 3, 2, 5, 6, 6, 8, 7, 7, 9, 6, 2, 0, 3, 8, 8, 7, 7, 7, 9, 0, 7, 2, 3, 8, 8, 8, 7, 7, 9, 0, 2, 8, 3, 8, 8, 7, 9, 9, 9, 0, 3, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 25, 49, 25, 25, 49, 25, 25, 49, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1521_valid : lpqSparseCertificateCheck lpqOrder10Cert1521 = true := by
  decide +kernel

theorem lpqOrder10Cert1521_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1521 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1521_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1521.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1521 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1521 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1521 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1521 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1521 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1521 lpqOrder10Cert1521_semantic_valid) s

theorem lpqOrder10Cert1521_real_primal_bound (x : Fin lpqOrder10Cert1521.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1521 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1521 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1521 lpqOrder10Cert1521_valid x h

def lpqOrder10Cert1522 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3995,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 4, 4, 2, 2, 0, 2, 5, 1, 3, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 9, 0, 2, 0, 2, 6, 1, 8, 8, 7, 9, 1, 2, 1, 2, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 2, 8, 8, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 8, 8, 7, 9, 6, 2, 0, 2, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 7, 9, 0, 2, 8, 2, 8, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1522_valid : lpqSparseCertificateCheck lpqOrder10Cert1522 = true := by
  decide +kernel

theorem lpqOrder10Cert1522_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1522 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1522_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1522.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1522 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1522 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1522 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1522 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1522 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1522 lpqOrder10Cert1522_semantic_valid) s

theorem lpqOrder10Cert1522_real_primal_bound (x : Fin lpqOrder10Cert1522.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1522 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1522 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1522 lpqOrder10Cert1522_valid x h

def lpqOrder10Cert1523 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3996,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 4, 4, 4, 6, 1, 5, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 4, 6, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 4, 2, 4, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 2, 6, 1, 8, 8, 8, 9, 1, 2, 0, 2, 8, 6, 2, 7, 7, 9, 0, 2, 2, 2, 8, 6, 7, 3, 7, 9, 0, 3, 3, 3, 8, 6, 7, 7, 4, 9, 0, 4, 4, 2, 8, 6, 9, 9, 7, 5, 0, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 2, 8, 6, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 2, 8, 6, 9, 9, 7, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1523_valid : lpqSparseCertificateCheck lpqOrder10Cert1523 = true := by
  decide +kernel

theorem lpqOrder10Cert1523_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1523 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1523_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1523.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1523 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1523 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1523 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1523 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1523 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1523 lpqOrder10Cert1523_semantic_valid) s

theorem lpqOrder10Cert1523_real_primal_bound (x : Fin lpqOrder10Cert1523.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1523 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1523 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1523 lpqOrder10Cert1523_valid x h

def lpqOrder10Cert1524 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3997,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 2, 6, 1, 8, 8, 8, 9, 1, 2, 1, 2, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 4, 2, 8, 8, 9, 9, 7, 5, 0, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 2, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 2, 8, 8, 9, 9, 7, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1524_valid : lpqSparseCertificateCheck lpqOrder10Cert1524 = true := by
  decide +kernel

theorem lpqOrder10Cert1524_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1524 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1524_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1524.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1524 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1524 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1524 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1524 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1524 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1524 lpqOrder10Cert1524_semantic_valid) s

theorem lpqOrder10Cert1524_real_primal_bound (x : Fin lpqOrder10Cert1524.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1524 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1524 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1524 lpqOrder10Cert1524_valid x h

def lpqOrder10Cert1525 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3998,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 1, 3, 2, 0, 4, 6, 6, 4, 1, 5, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 4, 6, 2, 0, 2, 2, 5, 1, 3, 1, 4, 6, 2, 2, 0, 2, 5, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 5, 3, 0, 4, 2, 4, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 3, 3, 1, 2, 2, 0, 2, 3, 5, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 7, 8, 0, 2, 0, 5, 6, 1, 8, 7, 7, 8, 1, 2, 0, 5, 8, 6, 2, 7, 7, 8, 0, 2, 2, 3, 8, 6, 7, 3, 7, 9, 0, 3, 2, 3, 8, 6, 7, 7, 4, 9, 0, 4, 2, 4, 8, 6, 8, 9, 9, 5, 0, 2, 5, 5, 6, 6, 8, 7, 7, 8, 6, 2, 0, 5, 8, 6, 7, 7, 7, 8, 0, 7, 2, 3, 8, 6, 8, 7, 7, 8, 0, 2, 8, 5, 8, 6, 7, 9, 9, 9, 0, 3, 5, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1525_valid : lpqSparseCertificateCheck lpqOrder10Cert1525 = true := by
  decide +kernel

theorem lpqOrder10Cert1525_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1525 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1525_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1525.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1525 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1525 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1525 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1525 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1525 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1525 lpqOrder10Cert1525_semantic_valid) s

theorem lpqOrder10Cert1525_real_primal_bound (x : Fin lpqOrder10Cert1525.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1525 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1525 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1525 lpqOrder10Cert1525_valid x h

def lpqOrder10Cert1526 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3999,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 1, 3, 2, 0, 2, 4, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 4, 4, 2, 0, 2, 2, 5, 1, 3, 1, 4, 4, 2, 2, 0, 2, 5, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 5, 3, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 7, 8, 0, 2, 0, 5, 6, 1, 8, 7, 7, 8, 1, 2, 1, 5, 8, 8, 2, 7, 7, 8, 0, 2, 2, 3, 8, 8, 7, 3, 7, 9, 0, 3, 2, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 4, 8, 8, 8, 9, 9, 5, 0, 2, 5, 5, 6, 6, 8, 7, 7, 8, 6, 2, 0, 5, 8, 8, 7, 7, 7, 8, 0, 7, 2, 3, 8, 8, 8, 7, 7, 8, 0, 2, 8, 5, 8, 8, 7, 9, 9, 9, 0, 3, 5, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1526_valid : lpqSparseCertificateCheck lpqOrder10Cert1526 = true := by
  decide +kernel

theorem lpqOrder10Cert1526_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1526 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1526_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1526.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1526 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1526 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1526 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1526 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1526 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1526 lpqOrder10Cert1526_semantic_valid) s

theorem lpqOrder10Cert1526_real_primal_bound (x : Fin lpqOrder10Cert1526.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1526 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1526 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1526 lpqOrder10Cert1526_valid x h

def lpqOrder10Cert1527 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4000,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 3, 1, 2, 0, 4, 6, 4, 4, 1, 5, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 4, 6, 2, 0, 2, 2, 5, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 3, 5, 1, 1, 3, 1, 4, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 9, 0, 2, 2, 0, 6, 1, 9, 7, 9, 9, 1, 2, 2, 0, 9, 6, 2, 7, 7, 8, 0, 2, 2, 2, 9, 6, 7, 3, 7, 8, 0, 3, 3, 2, 9, 6, 7, 7, 4, 9, 0, 4, 2, 4, 9, 6, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 9, 7, 9, 9, 6, 2, 2, 0, 9, 6, 7, 7, 7, 8, 0, 7, 2, 2, 9, 6, 8, 8, 7, 8, 0, 2, 8, 2, 9, 6, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1527_valid : lpqSparseCertificateCheck lpqOrder10Cert1527 = true := by
  decide +kernel

theorem lpqOrder10Cert1527_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1527 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1527_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1527.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1527 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1527 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1527 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1527 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1527 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1527 lpqOrder10Cert1527_semantic_valid) s

theorem lpqOrder10Cert1527_real_primal_bound (x : Fin lpqOrder10Cert1527.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1527 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1527 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1527 lpqOrder10Cert1527_valid x h

def lpqOrder10Cert1528 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4001,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 2, 5, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 3, 3, 1, 1, 3, 1, 4, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 9, 0, 2, 2, 0, 6, 1, 9, 7, 9, 9, 1, 2, 2, 1, 9, 9, 2, 7, 7, 8, 0, 2, 2, 2, 9, 9, 7, 3, 7, 8, 0, 3, 3, 2, 9, 9, 7, 7, 4, 9, 0, 4, 2, 4, 9, 9, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 9, 7, 9, 9, 6, 2, 2, 0, 9, 9, 7, 7, 7, 8, 0, 7, 2, 2, 9, 9, 8, 8, 7, 8, 0, 2, 8, 2, 9, 9, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 3), (1, 3), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1528_valid : lpqSparseCertificateCheck lpqOrder10Cert1528 = true := by
  decide +kernel

theorem lpqOrder10Cert1528_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1528 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1528_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1528.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1528 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1528 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1528 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1528 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1528 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1528 lpqOrder10Cert1528_semantic_valid) s

theorem lpqOrder10Cert1528_real_primal_bound (x : Fin lpqOrder10Cert1528.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1528 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1528 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1528 lpqOrder10Cert1528_valid x h

def lpqOrder10Cert1529 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4003,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 4, 4, 4, 4, 1, 5, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 3, 5, 1, 1, 3, 1, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 0, 6, 1, 9, 9, 9, 9, 1, 2, 2, 0, 9, 6, 2, 7, 7, 8, 0, 2, 2, 2, 9, 6, 7, 3, 7, 8, 0, 3, 3, 3, 9, 6, 7, 7, 4, 9, 0, 4, 2, 4, 9, 6, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 0, 9, 6, 7, 7, 7, 8, 0, 7, 2, 2, 9, 6, 8, 8, 7, 8, 0, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1529_valid : lpqSparseCertificateCheck lpqOrder10Cert1529 = true := by
  decide +kernel

theorem lpqOrder10Cert1529_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1529 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1529_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1529.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1529 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1529 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1529 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1529 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1529 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1529 lpqOrder10Cert1529_semantic_valid) s

theorem lpqOrder10Cert1529_real_primal_bound (x : Fin lpqOrder10Cert1529.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1529 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1529 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1529 lpqOrder10Cert1529_valid x h

def lpqOrder10Cert1530 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4004,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 3, 3, 1, 1, 3, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 0, 6, 1, 9, 9, 9, 9, 1, 2, 2, 1, 9, 9, 2, 7, 7, 8, 0, 2, 2, 2, 9, 9, 7, 3, 7, 8, 0, 3, 3, 3, 9, 9, 7, 7, 4, 9, 0, 4, 2, 4, 9, 9, 8, 8, 9, 5, 0, 2, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 0, 9, 9, 7, 7, 7, 8, 0, 7, 2, 2, 9, 9, 8, 8, 7, 8, 0, 2, 8, 2, 9, 9, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1530_valid : lpqSparseCertificateCheck lpqOrder10Cert1530 = true := by
  decide +kernel

theorem lpqOrder10Cert1530_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1530 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1530_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1530.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1530 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1530 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1530 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1530 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1530 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1530 lpqOrder10Cert1530_semantic_valid) s

theorem lpqOrder10Cert1530_real_primal_bound (x : Fin lpqOrder10Cert1530.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1530 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1530 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1530 lpqOrder10Cert1530_valid x h

def lpqOrder10Cert1531 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4005,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 5, 1, 4, 4, 2, 2, 0, 3, 3, 3, 5, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 1, 3, 1, 5, 5, 2, 2, 4, 0, 4, 3, 1, 3, 1, 1, 2, 2, 2, 4, 0, 3, 3, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 8, 0, 2, 2, 6, 6, 1, 9, 9, 9, 8, 1, 2, 2, 6, 6, 6, 2, 7, 7, 8, 9, 2, 2, 2, 6, 6, 7, 3, 7, 8, 9, 3, 3, 3, 6, 6, 7, 7, 4, 8, 9, 4, 2, 4, 6, 6, 8, 8, 7, 5, 9, 2, 5, 2, 6, 6, 9, 9, 9, 8, 6, 2, 2, 6, 6, 6, 7, 7, 7, 8, 9, 7, 2, 2, 6, 6, 8, 8, 7, 8, 9, 2, 8, 2, 6, 6, 9, 9, 9, 8, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (4, 5), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1531_valid : lpqSparseCertificateCheck lpqOrder10Cert1531 = true := by
  decide +kernel

theorem lpqOrder10Cert1531_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1531 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1531_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1531.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1531 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1531 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1531 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1531 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1531 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1531 lpqOrder10Cert1531_semantic_valid) s

theorem lpqOrder10Cert1531_real_primal_bound (x : Fin lpqOrder10Cert1531.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1531 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1531 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1531 lpqOrder10Cert1531_valid x h

def lpqOrder10Cert1532 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4006,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 3, 3, 5, 5, 2, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 4, 4, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 7, 9, 9, 0, 2, 2, 6, 7, 8, 7, 3, 9, 9, 0, 3, 3, 6, 6, 6, 7, 7, 4, 9, 9, 0, 1, 4, 6, 6, 7, 7, 9, 5, 9, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 6, 7, 6, 7, 7, 9, 9, 0, 7, 2, 6, 6, 8, 8, 8, 9, 9, 1, 2, 8, 6, 6, 6, 7, 7, 9, 9, 9, 0, 1, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1532_valid : lpqSparseCertificateCheck lpqOrder10Cert1532 = true := by
  decide +kernel

theorem lpqOrder10Cert1532_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1532 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1532_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1532.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1532 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1532 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1532 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1532 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1532 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1532 lpqOrder10Cert1532_semantic_valid) s

theorem lpqOrder10Cert1532_real_primal_bound (x : Fin lpqOrder10Cert1532.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1532 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1532 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1532 lpqOrder10Cert1532_valid x h

def lpqOrder10Cert1533 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4007,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 3, 3, 1, 4, 4, 2, 2, 0, 3, 5, 3, 3, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 5, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 9, 0, 2, 2, 6, 6, 1, 9, 7, 9, 9, 1, 2, 2, 6, 6, 6, 2, 7, 7, 8, 9, 2, 2, 2, 6, 6, 7, 3, 7, 8, 9, 3, 3, 2, 6, 6, 7, 7, 4, 9, 9, 4, 2, 4, 6, 6, 8, 8, 9, 5, 9, 2, 5, 5, 6, 6, 9, 7, 9, 9, 6, 2, 2, 6, 6, 6, 7, 7, 7, 8, 9, 7, 2, 2, 6, 6, 8, 8, 7, 8, 9, 2, 8, 2, 6, 6, 9, 7, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1533_valid : lpqSparseCertificateCheck lpqOrder10Cert1533 = true := by
  decide +kernel

theorem lpqOrder10Cert1533_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1533 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1533_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1533.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1533 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1533 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1533 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1533 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1533 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1533 lpqOrder10Cert1533_semantic_valid) s

theorem lpqOrder10Cert1533_real_primal_bound (x : Fin lpqOrder10Cert1533.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1533 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1533 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1533 lpqOrder10Cert1533_valid x h

def lpqOrder10Cert1534 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4008,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 4, 2, 2, 0, 3, 3, 3, 3, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 6, 6, 1, 9, 9, 9, 9, 1, 2, 2, 6, 6, 6, 2, 7, 7, 8, 9, 2, 2, 2, 6, 6, 7, 3, 7, 8, 9, 3, 3, 3, 6, 6, 7, 7, 4, 9, 9, 4, 2, 4, 6, 6, 8, 8, 9, 5, 9, 2, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 6, 6, 6, 7, 7, 7, 8, 9, 7, 2, 2, 6, 6, 8, 8, 7, 8, 9, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1534_valid : lpqSparseCertificateCheck lpqOrder10Cert1534 = true := by
  decide +kernel

theorem lpqOrder10Cert1534_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1534 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1534_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1534.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1534 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1534 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1534 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1534 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1534 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1534 lpqOrder10Cert1534_semantic_valid) s

theorem lpqOrder10Cert1534_real_primal_bound (x : Fin lpqOrder10Cert1534.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1534 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1534 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1534 lpqOrder10Cert1534_valid x h

def lpqOrder10Cert1535 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4010,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 1, 0, 0, 8, 6, 2, 8, 8, 9, 0, 0, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1535_valid : lpqSparseCertificateCheck lpqOrder10Cert1535 = true := by
  decide +kernel

theorem lpqOrder10Cert1535_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1535 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1535_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1535.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1535 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1535 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1535 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1535 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1535 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1535 lpqOrder10Cert1535_semantic_valid) s

theorem lpqOrder10Cert1535_real_primal_bound (x : Fin lpqOrder10Cert1535.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1535 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1535 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1535 lpqOrder10Cert1535_valid x h

end Erdos23
