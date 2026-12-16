module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1440 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3861,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 0, 2, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1440_valid : lpqSparseCertificateCheck lpqOrder10Cert1440 = true := by
  decide +kernel

theorem lpqOrder10Cert1440_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1440 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1440_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1440.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1440 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1440 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1440 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1440 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1440 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1440 lpqOrder10Cert1440_semantic_valid) s

theorem lpqOrder10Cert1440_real_primal_bound (x : Fin lpqOrder10Cert1440.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1440 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1440 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1440 lpqOrder10Cert1440_valid x h

def lpqOrder10Cert1441 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3862,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 1, 2, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1441_valid : lpqSparseCertificateCheck lpqOrder10Cert1441 = true := by
  decide +kernel

theorem lpqOrder10Cert1441_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1441 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1441_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1441.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1441 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1441 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1441 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1441 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1441 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1441 lpqOrder10Cert1441_semantic_valid) s

theorem lpqOrder10Cert1441_real_primal_bound (x : Fin lpqOrder10Cert1441.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1441 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1441 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1441 lpqOrder10Cert1441_valid x h

def lpqOrder10Cert1442 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3870,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 0, 0, 0, 0, 7, 1, 7, 8, 9, 9, 0, 1, 1, 0, 7, 7, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 7, 7, 9, 4, 9, 0, 0, 0, 4, 9, 7, 7, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 7, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1442_valid : lpqSparseCertificateCheck lpqOrder10Cert1442 = true := by
  decide +kernel

theorem lpqOrder10Cert1442_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1442 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1442_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1442.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1442 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1442 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1442 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1442 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1442 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1442 lpqOrder10Cert1442_semantic_valid) s

theorem lpqOrder10Cert1442_real_primal_bound (x : Fin lpqOrder10Cert1442.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1442 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1442 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1442 lpqOrder10Cert1442_valid x h

def lpqOrder10Cert1443 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3877,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 8, 7, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 2, 7, 8, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 2, 7, 8, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 3), (1, 5), (3, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1443_valid : lpqSparseCertificateCheck lpqOrder10Cert1443 = true := by
  decide +kernel

theorem lpqOrder10Cert1443_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1443 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1443_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1443.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1443 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1443 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1443 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1443 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1443 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1443 lpqOrder10Cert1443_semantic_valid) s

theorem lpqOrder10Cert1443_real_primal_bound (x : Fin lpqOrder10Cert1443.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1443 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1443 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1443 lpqOrder10Cert1443_valid x h

def lpqOrder10Cert1444 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3878,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 4, 4, 6, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 6, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 7, 7, 8, 9, 1, 0, 0, 2, 7, 6, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 7, 6, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 7, 6, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1444_valid : lpqSparseCertificateCheck lpqOrder10Cert1444 = true := by
  decide +kernel

theorem lpqOrder10Cert1444_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1444 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1444_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1444.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1444 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1444 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1444 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1444 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1444 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1444 lpqOrder10Cert1444_semantic_valid) s

theorem lpqOrder10Cert1444_real_primal_bound (x : Fin lpqOrder10Cert1444.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1444 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1444 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1444 lpqOrder10Cert1444_valid x h

def lpqOrder10Cert1445 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3879,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 2, 6, 1, 8, 8, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 2, 7, 8, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 2, 7, 6, 7, 7, 8, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 7, 8, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (478, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1445_valid : lpqSparseCertificateCheck lpqOrder10Cert1445 = true := by
  decide +kernel

theorem lpqOrder10Cert1445_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1445 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1445_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1445.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1445 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1445 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1445 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1445 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1445 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1445 lpqOrder10Cert1445_semantic_valid) s

theorem lpqOrder10Cert1445_real_primal_bound (x : Fin lpqOrder10Cert1445.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1445 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1445 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1445 lpqOrder10Cert1445_valid x h

def lpqOrder10Cert1446 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3880,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 8, 8, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 8, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 2, 7, 8, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 8, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1446_valid : lpqSparseCertificateCheck lpqOrder10Cert1446 = true := by
  decide +kernel

theorem lpqOrder10Cert1446_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1446 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1446_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1446.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1446 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1446 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1446 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1446 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1446 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1446 lpqOrder10Cert1446_semantic_valid) s

theorem lpqOrder10Cert1446_real_primal_bound (x : Fin lpqOrder10Cert1446.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1446 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1446 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1446 lpqOrder10Cert1446_valid x h

def lpqOrder10Cert1447 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3881,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 4, 3, 1, 3, 1, 2, 4, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 0, 1, 4, 7, 6, 2, 7, 9, 8, 0, 2, 0, 2, 7, 6, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 7, 7, 8, 5, 0, 0, 5, 4, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 7, 7, 8, 8, 0, 0, 8, 4, 7, 8, 9, 9, 9, 8, 0, 2, 4, 9],
  demands := [(1, 2), (1, 3), (2, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(326, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1447_valid : lpqSparseCertificateCheck lpqOrder10Cert1447 = true := by
  decide +kernel

theorem lpqOrder10Cert1447_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1447 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1447_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1447.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1447 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1447 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1447 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1447 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1447 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1447 lpqOrder10Cert1447_semantic_valid) s

theorem lpqOrder10Cert1447_real_primal_bound (x : Fin lpqOrder10Cert1447.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1447 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1447 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1447 lpqOrder10Cert1447_valid x h

def lpqOrder10Cert1448 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3882,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 5, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 0, 0, 2, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 8, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 7, 6, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1448_valid : lpqSparseCertificateCheck lpqOrder10Cert1448 = true := by
  decide +kernel

theorem lpqOrder10Cert1448_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1448 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1448_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1448.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1448 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1448 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1448 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1448 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1448 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1448 lpqOrder10Cert1448_semantic_valid) s

theorem lpqOrder10Cert1448_real_primal_bound (x : Fin lpqOrder10Cert1448.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1448 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1448 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1448 lpqOrder10Cert1448_valid x h

def lpqOrder10Cert1449 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3883,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 2, 6, 1, 8, 7, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 8, 0, 3, 2, 3, 6, 8, 8, 9, 4, 8, 1, 2, 4, 4, 6, 8, 8, 7, 8, 5, 1, 2, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 1, 2, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 6, 8, 8, 7, 8, 8, 1, 2, 8, 2, 7, 8, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 3), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1449_valid : lpqSparseCertificateCheck lpqOrder10Cert1449 = true := by
  decide +kernel

theorem lpqOrder10Cert1449_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1449 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1449_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1449.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1449 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1449 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1449 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1449 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1449 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1449 lpqOrder10Cert1449_semantic_valid) s

theorem lpqOrder10Cert1449_real_primal_bound (x : Fin lpqOrder10Cert1449.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1449 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1449 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1449 lpqOrder10Cert1449_valid x h

def lpqOrder10Cert1450 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3884,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 8, 7, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 7, 8, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(1, 3), (3, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1450_valid : lpqSparseCertificateCheck lpqOrder10Cert1450 = true := by
  decide +kernel

theorem lpqOrder10Cert1450_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1450 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1450_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1450.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1450 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1450 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1450 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1450 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1450 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1450 lpqOrder10Cert1450_semantic_valid) s

theorem lpqOrder10Cert1450_real_primal_bound (x : Fin lpqOrder10Cert1450.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1450 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1450 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1450 lpqOrder10Cert1450_valid x h

def lpqOrder10Cert1451 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3885,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 4, 4, 6, 6, 1, 3, 5, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 4, 6, 2, 2, 0, 2, 5, 3, 1, 1, 4, 6, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 3, 5, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 2, 2, 6, 1, 7, 7, 8, 8, 1, 0, 2, 2, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 3, 7, 6, 8, 8, 4, 8, 0, 2, 4, 4, 7, 6, 8, 8, 8, 5, 0, 2, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 2, 2, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 7, 6, 8, 8, 8, 8, 0, 2, 8, 2, 7, 6, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(478, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1451_valid : lpqSparseCertificateCheck lpqOrder10Cert1451 = true := by
  decide +kernel

theorem lpqOrder10Cert1451_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1451 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1451_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1451.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1451 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1451 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1451 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1451 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1451 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1451 lpqOrder10Cert1451_semantic_valid) s

theorem lpqOrder10Cert1451_real_primal_bound (x : Fin lpqOrder10Cert1451.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1451 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1451 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1451 lpqOrder10Cert1451_valid x h

def lpqOrder10Cert1452 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3886,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 5, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 0, 0, 2, 7, 6, 2, 7, 8, 8, 0, 2, 2, 2, 7, 6, 7, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 7, 6, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1452_valid : lpqSparseCertificateCheck lpqOrder10Cert1452 = true := by
  decide +kernel

theorem lpqOrder10Cert1452_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1452 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1452_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1452.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1452 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1452 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1452 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1452 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1452 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1452 lpqOrder10Cert1452_semantic_valid) s

theorem lpqOrder10Cert1452_real_primal_bound (x : Fin lpqOrder10Cert1452.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1452 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1452 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1452 lpqOrder10Cert1452_valid x h

def lpqOrder10Cert1453 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3887,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 2, 6, 1, 8, 8, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 3, 6, 8, 8, 8, 4, 8, 1, 2, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 1, 2, 7, 6, 7, 7, 8, 8, 0, 7, 2, 2, 6, 8, 8, 8, 8, 8, 1, 2, 8, 2, 7, 8, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1453_valid : lpqSparseCertificateCheck lpqOrder10Cert1453 = true := by
  decide +kernel

theorem lpqOrder10Cert1453_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1453 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1453_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1453.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1453 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1453 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1453 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1453 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1453 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1453 lpqOrder10Cert1453_semantic_valid) s

theorem lpqOrder10Cert1453_real_primal_bound (x : Fin lpqOrder10Cert1453.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1453 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1453 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1453 lpqOrder10Cert1453_valid x h

def lpqOrder10Cert1454 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3888,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 8, 8, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 8, 8, 0, 2, 2, 2, 7, 8, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 6, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 8, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1454_valid : lpqSparseCertificateCheck lpqOrder10Cert1454 = true := by
  decide +kernel

theorem lpqOrder10Cert1454_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1454 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1454_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1454.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1454 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1454 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1454 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1454 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1454 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1454 lpqOrder10Cert1454_semantic_valid) s

theorem lpqOrder10Cert1454_real_primal_bound (x : Fin lpqOrder10Cert1454.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1454 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1454 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1454 lpqOrder10Cert1454_valid x h

def lpqOrder10Cert1455 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3895,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 9, 7, 7, 9, 9, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 7, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1455_valid : lpqSparseCertificateCheck lpqOrder10Cert1455 = true := by
  decide +kernel

theorem lpqOrder10Cert1455_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1455 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1455_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1455.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1455 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1455 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1455 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1455 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1455 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1455 lpqOrder10Cert1455_semantic_valid) s

theorem lpqOrder10Cert1455_real_primal_bound (x : Fin lpqOrder10Cert1455.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1455 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1455 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1455 lpqOrder10Cert1455_valid x h

def lpqOrder10Cert1456 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3900,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 7, 7, 8, 9, 1, 1, 1, 2, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 2, 7, 7, 9, 9, 8, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 7, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1456_valid : lpqSparseCertificateCheck lpqOrder10Cert1456 = true := by
  decide +kernel

theorem lpqOrder10Cert1456_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1456 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1456_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1456.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1456 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1456 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1456 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1456 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1456 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1456 lpqOrder10Cert1456_semantic_valid) s

theorem lpqOrder10Cert1456_real_primal_bound (x : Fin lpqOrder10Cert1456.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1456 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1456 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1456 lpqOrder10Cert1456_valid x h

def lpqOrder10Cert1457 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3901,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 1, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(3, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1457_valid : lpqSparseCertificateCheck lpqOrder10Cert1457 = true := by
  decide +kernel

theorem lpqOrder10Cert1457_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1457 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1457_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1457.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1457 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1457 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1457 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1457 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1457 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1457 lpqOrder10Cert1457_semantic_valid) s

theorem lpqOrder10Cert1457_real_primal_bound (x : Fin lpqOrder10Cert1457.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1457 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1457 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1457 lpqOrder10Cert1457_valid x h

def lpqOrder10Cert1458 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3902,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 0, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1458_valid : lpqSparseCertificateCheck lpqOrder10Cert1458 = true := by
  decide +kernel

theorem lpqOrder10Cert1458_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1458 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1458_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1458.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1458 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1458 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1458 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1458 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1458 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1458 lpqOrder10Cert1458_semantic_valid) s

theorem lpqOrder10Cert1458_real_primal_bound (x : Fin lpqOrder10Cert1458.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1458 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1458 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1458 lpqOrder10Cert1458_valid x h

def lpqOrder10Cert1459 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3903,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 1, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 8, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1459_valid : lpqSparseCertificateCheck lpqOrder10Cert1459 = true := by
  decide +kernel

theorem lpqOrder10Cert1459_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1459 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1459_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1459.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1459 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1459 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1459 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1459 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1459 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1459 lpqOrder10Cert1459_semantic_valid) s

theorem lpqOrder10Cert1459_real_primal_bound (x : Fin lpqOrder10Cert1459.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1459 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1459 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1459 lpqOrder10Cert1459_valid x h

def lpqOrder10Cert1460 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3911,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 3, 1, 2, 0, 2, 4, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 4, 5, 1, 1, 3, 4, 4, 2, 2, 0, 4, 5, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 5, 3, 0, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 3, 3, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 7, 9, 0, 2, 2, 0, 6, 1, 9, 7, 7, 9, 1, 2, 2, 1, 9, 9, 2, 7, 7, 9, 0, 2, 2, 2, 9, 9, 7, 3, 7, 9, 0, 3, 3, 2, 9, 9, 7, 7, 4, 9, 0, 4, 4, 2, 9, 9, 9, 7, 7, 5, 0, 2, 2, 5, 6, 6, 9, 7, 7, 9, 6, 2, 2, 0, 9, 9, 7, 7, 7, 9, 0, 7, 2, 2, 9, 9, 8, 8, 8, 9, 0, 2, 8, 2, 9, 9, 9, 7, 7, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (3, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1460_valid : lpqSparseCertificateCheck lpqOrder10Cert1460 = true := by
  decide +kernel

theorem lpqOrder10Cert1460_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1460 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1460_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1460.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1460 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1460 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1460 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1460 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1460 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1460 lpqOrder10Cert1460_semantic_valid) s

theorem lpqOrder10Cert1460_real_primal_bound (x : Fin lpqOrder10Cert1460.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1460 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1460 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1460 lpqOrder10Cert1460_valid x h

def lpqOrder10Cert1461 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3912,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 3, 1, 2, 0, 4, 4, 6, 4, 1, 5, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 4, 6, 2, 2, 0, 4, 5, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 3, 5, 1, 1, 1, 3, 4, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 7, 9, 0, 2, 2, 0, 6, 1, 9, 9, 7, 9, 1, 2, 2, 0, 9, 6, 2, 7, 7, 9, 0, 2, 2, 2, 9, 6, 7, 3, 7, 9, 0, 3, 3, 3, 9, 6, 7, 7, 4, 9, 0, 4, 4, 2, 9, 6, 9, 9, 7, 5, 0, 2, 2, 5, 6, 6, 9, 9, 7, 9, 6, 2, 2, 0, 9, 6, 7, 7, 7, 9, 0, 7, 2, 2, 9, 6, 8, 8, 8, 9, 0, 2, 8, 2, 9, 6, 9, 9, 7, 9, 0, 2, 2, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1461_valid : lpqSparseCertificateCheck lpqOrder10Cert1461 = true := by
  decide +kernel

theorem lpqOrder10Cert1461_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1461 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1461_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1461.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1461 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1461 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1461 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1461 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1461 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1461 lpqOrder10Cert1461_semantic_valid) s

theorem lpqOrder10Cert1461_real_primal_bound (x : Fin lpqOrder10Cert1461.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1461 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1461 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1461 lpqOrder10Cert1461_valid x h

def lpqOrder10Cert1462 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3913,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 3, 1, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 4, 5, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 3, 3, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 7, 9, 0, 2, 2, 0, 6, 1, 9, 9, 7, 9, 1, 2, 2, 1, 9, 9, 2, 7, 7, 9, 0, 2, 2, 2, 9, 9, 7, 3, 7, 9, 0, 3, 3, 3, 9, 9, 7, 7, 4, 9, 0, 4, 4, 2, 9, 9, 9, 9, 7, 5, 0, 2, 2, 5, 6, 6, 9, 9, 7, 9, 6, 2, 2, 0, 9, 9, 7, 7, 7, 9, 0, 7, 2, 2, 9, 9, 8, 8, 8, 9, 0, 2, 8, 2, 9, 9, 9, 9, 7, 9, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1462_valid : lpqSparseCertificateCheck lpqOrder10Cert1462 = true := by
  decide +kernel

theorem lpqOrder10Cert1462_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1462 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1462_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1462.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1462 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1462 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1462 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1462 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1462 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1462 lpqOrder10Cert1462_semantic_valid) s

theorem lpqOrder10Cert1462_real_primal_bound (x : Fin lpqOrder10Cert1462.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1462 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1462 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1462 lpqOrder10Cert1462_valid x h

def lpqOrder10Cert1463 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3915,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 4, 4, 4, 4, 1, 5, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 3, 5, 1, 1, 1, 3, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 0, 6, 1, 9, 9, 9, 9, 1, 2, 2, 0, 9, 6, 2, 7, 7, 9, 0, 2, 2, 2, 9, 6, 7, 3, 7, 9, 0, 3, 3, 3, 9, 6, 7, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 0, 9, 6, 7, 7, 7, 9, 0, 7, 2, 2, 9, 6, 8, 8, 8, 9, 0, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1463_valid : lpqSparseCertificateCheck lpqOrder10Cert1463 = true := by
  decide +kernel

theorem lpqOrder10Cert1463_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1463 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1463_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1463.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1463 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1463 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1463 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1463 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1463 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1463 lpqOrder10Cert1463_semantic_valid) s

theorem lpqOrder10Cert1463_real_primal_bound (x : Fin lpqOrder10Cert1463.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1463 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1463 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1463 lpqOrder10Cert1463_valid x h

def lpqOrder10Cert1464 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3916,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 3, 3, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 0, 6, 1, 9, 9, 9, 9, 1, 2, 2, 1, 9, 9, 2, 7, 7, 9, 0, 2, 2, 2, 9, 9, 7, 3, 7, 9, 0, 3, 3, 3, 9, 9, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 0, 9, 9, 7, 7, 7, 9, 0, 7, 2, 2, 9, 9, 8, 8, 8, 9, 0, 2, 8, 2, 9, 9, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1464_valid : lpqSparseCertificateCheck lpqOrder10Cert1464 = true := by
  decide +kernel

theorem lpqOrder10Cert1464_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1464 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1464_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1464.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1464 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1464 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1464 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1464 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1464 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1464 lpqOrder10Cert1464_semantic_valid) s

theorem lpqOrder10Cert1464_real_primal_bound (x : Fin lpqOrder10Cert1464.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1464 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1464 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1464 lpqOrder10Cert1464_valid x h

def lpqOrder10Cert1465 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3918,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 5, 3, 1, 4, 4, 2, 2, 0, 3, 3, 5, 3, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 5, 5, 2, 2, 0, 4, 4, 1, 1, 3, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 7, 9, 0, 2, 2, 6, 6, 1, 9, 9, 7, 9, 1, 2, 2, 6, 6, 6, 2, 7, 7, 9, 9, 2, 2, 2, 6, 6, 7, 3, 7, 9, 9, 3, 3, 3, 6, 6, 7, 7, 4, 9, 9, 4, 4, 2, 6, 6, 9, 9, 7, 5, 9, 2, 2, 5, 6, 6, 9, 9, 7, 9, 6, 2, 2, 6, 6, 6, 7, 7, 7, 9, 9, 7, 2, 2, 6, 6, 8, 8, 8, 9, 9, 2, 8, 2, 6, 6, 9, 9, 7, 9, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1465_valid : lpqSparseCertificateCheck lpqOrder10Cert1465 = true := by
  decide +kernel

theorem lpqOrder10Cert1465_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1465 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1465_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1465.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1465 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1465 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1465 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1465 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1465 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1465 lpqOrder10Cert1465_semantic_valid) s

theorem lpqOrder10Cert1465_real_primal_bound (x : Fin lpqOrder10Cert1465.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1465 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1465 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1465 lpqOrder10Cert1465_valid x h

def lpqOrder10Cert1466 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3919,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 4, 2, 2, 0, 3, 3, 3, 3, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 6, 6, 1, 9, 9, 9, 9, 1, 2, 2, 6, 6, 6, 2, 7, 7, 9, 9, 2, 2, 2, 6, 6, 7, 3, 7, 9, 9, 3, 3, 3, 6, 6, 7, 7, 4, 9, 9, 4, 4, 4, 6, 6, 9, 9, 9, 5, 9, 2, 2, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 6, 6, 6, 7, 7, 7, 9, 9, 7, 2, 2, 6, 6, 8, 8, 8, 9, 9, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1466_valid : lpqSparseCertificateCheck lpqOrder10Cert1466 = true := by
  decide +kernel

theorem lpqOrder10Cert1466_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1466 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1466_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1466.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1466 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1466 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1466 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1466 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1466 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1466 lpqOrder10Cert1466_semantic_valid) s

theorem lpqOrder10Cert1466_real_primal_bound (x : Fin lpqOrder10Cert1466.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1466 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1466 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1466 lpqOrder10Cert1466_valid x h

def lpqOrder10Cert1467 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3921,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 5, 5, 5, 3, 1, 4, 4, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 4, 4, 4, 2, 0, 3, 3, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 0, 6, 6, 7, 6, 2, 8, 8, 8, 0, 2, 6, 6, 6, 6, 7, 3, 8, 8, 8, 0, 3, 3, 6, 6, 7, 8, 4, 8, 8, 0, 4, 4, 6, 6, 7, 8, 8, 5, 8, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 6, 7, 8, 8, 8, 0, 7, 6, 6, 6, 6, 7, 8, 8, 8, 8, 0, 8, 3, 6, 6, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(1, 2), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1467_valid : lpqSparseCertificateCheck lpqOrder10Cert1467 = true := by
  decide +kernel

theorem lpqOrder10Cert1467_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1467 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1467_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1467.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1467 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1467 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1467 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1467 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1467 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1467 lpqOrder10Cert1467_semantic_valid) s

theorem lpqOrder10Cert1467_real_primal_bound (x : Fin lpqOrder10Cert1467.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1467 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1467 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1467 lpqOrder10Cert1467_valid x h

def lpqOrder10Cert1468 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3922,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 1, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 2, 1, 2, 2, 1, 2, 0, 3, 3, 3, 2, 1, 2, 2, 1, 3, 3, 0, 2, 2, 3, 4, 1, 1, 2, 3, 3, 2, 0, 2, 3, 4, 1, 1, 2, 3, 3, 2, 2, 0, 3, 4, 1, 1, 2, 2, 2, 3, 3, 3, 0, 3, 2, 2, 1, 1, 1, 4, 4, 4, 3, 0, 3, 3, 2, 2, 2, 1, 1, 1, 2, 3, 0, 2, 1, 2, 2, 1, 1, 1, 2, 3, 2, 0, 1, 1, 1, 2, 2, 2, 1, 2, 1, 1, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 9, 9, 0, 6, 1, 7, 7, 7, 9, 1, 9, 9, 1, 9, 9, 2, 7, 7, 9, 0, 2, 2, 7, 9, 9, 7, 3, 7, 9, 0, 3, 3, 7, 9, 9, 7, 7, 4, 9, 0, 4, 4, 7, 9, 9, 7, 7, 7, 5, 0, 9, 9, 5, 6, 6, 7, 7, 7, 9, 6, 9, 9, 0, 9, 9, 7, 7, 7, 9, 0, 7, 2, 7, 9, 9, 8, 8, 8, 9, 0, 2, 8, 8, 9, 9, 7, 7, 7, 9, 0, 9, 9, 9],
  demands := [(2, 6), (3, 6), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1468_valid : lpqSparseCertificateCheck lpqOrder10Cert1468 = true := by
  decide +kernel

theorem lpqOrder10Cert1468_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1468 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1468_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1468.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1468 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1468 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1468 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1468 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1468 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1468 lpqOrder10Cert1468_semantic_valid) s

theorem lpqOrder10Cert1468_real_primal_bound (x : Fin lpqOrder10Cert1468.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1468 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1468 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1468 lpqOrder10Cert1468_valid x h

def lpqOrder10Cert1469 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3923,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 3, 1, 3, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 0, 0, 0, 0, 7, 1, 7, 8, 8, 8, 0, 1, 0, 0, 7, 7, 2, 8, 8, 8, 0, 2, 0, 0, 8, 7, 7, 3, 8, 8, 0, 0, 3, 3, 8, 7, 7, 8, 4, 8, 0, 0, 4, 4, 8, 7, 7, 8, 8, 5, 0, 0, 5, 5, 6, 7, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 7, 7, 8, 8, 8, 0, 0, 8, 0, 9, 7, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1469_valid : lpqSparseCertificateCheck lpqOrder10Cert1469 = true := by
  decide +kernel

theorem lpqOrder10Cert1469_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1469 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1469_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1469.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1469 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1469 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1469 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1469 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1469 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1469 lpqOrder10Cert1469_semantic_valid) s

theorem lpqOrder10Cert1469_real_primal_bound (x : Fin lpqOrder10Cert1469.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1469 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1469 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1469 lpqOrder10Cert1469_valid x h

def lpqOrder10Cert1470 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3927,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 9, 9, 8, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 9, 0, 2, 2, 2, 8, 9, 7, 3, 7, 9, 0, 3, 3, 3, 8, 9, 7, 7, 4, 9, 0, 4, 4, 2, 9, 9, 9, 9, 8, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(1, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1470_valid : lpqSparseCertificateCheck lpqOrder10Cert1470 = true := by
  decide +kernel

theorem lpqOrder10Cert1470_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1470 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1470_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1470.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1470 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1470 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1470 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1470 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1470 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1470 lpqOrder10Cert1470_semantic_valid) s

theorem lpqOrder10Cert1470_real_primal_bound (x : Fin lpqOrder10Cert1470.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1470 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1470 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1470 lpqOrder10Cert1470_valid x h

def lpqOrder10Cert1471 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3928,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 0, 0, 8, 6, 2, 7, 7, 9, 0, 2, 2, 2, 8, 6, 7, 3, 7, 9, 0, 3, 3, 3, 8, 6, 7, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 6, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1471_valid : lpqSparseCertificateCheck lpqOrder10Cert1471 = true := by
  decide +kernel

theorem lpqOrder10Cert1471_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1471 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1471_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1471.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1471 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1471 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1471 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1471 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1471 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1471 lpqOrder10Cert1471_semantic_valid) s

theorem lpqOrder10Cert1471_real_primal_bound (x : Fin lpqOrder10Cert1471.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1471 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1471 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1471 lpqOrder10Cert1471_valid x h

def lpqOrder10Cert1472 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3929,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 1, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 9, 0, 2, 2, 2, 8, 9, 7, 3, 7, 9, 0, 3, 3, 3, 8, 9, 7, 7, 4, 9, 0, 4, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 1, 8, 9, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [(0, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1472_valid : lpqSparseCertificateCheck lpqOrder10Cert1472 = true := by
  decide +kernel

theorem lpqOrder10Cert1472_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1472 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1472_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1472.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1472 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1472 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1472 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1472 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1472 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1472 lpqOrder10Cert1472_semantic_valid) s

theorem lpqOrder10Cert1472_real_primal_bound (x : Fin lpqOrder10Cert1472.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1472 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1472 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1472 lpqOrder10Cert1472_valid x h

def lpqOrder10Cert1473 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3930,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 9, 0, 2, 2, 2, 8, 9, 7, 3, 7, 9, 0, 3, 3, 3, 8, 9, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 7, 9, 0, 7, 2, 2, 8, 6, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1473_valid : lpqSparseCertificateCheck lpqOrder10Cert1473 = true := by
  decide +kernel

theorem lpqOrder10Cert1473_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1473 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1473_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1473.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1473 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1473 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1473 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1473 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1473 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1473 lpqOrder10Cert1473_semantic_valid) s

theorem lpqOrder10Cert1473_real_primal_bound (x : Fin lpqOrder10Cert1473.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1473 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1473 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1473 lpqOrder10Cert1473_valid x h

def lpqOrder10Cert1474 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3934,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 3, 3, 8, 8, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1474_valid : lpqSparseCertificateCheck lpqOrder10Cert1474 = true := by
  decide +kernel

theorem lpqOrder10Cert1474_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1474 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1474_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1474.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1474 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1474 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1474 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1474 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1474 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1474 lpqOrder10Cert1474_semantic_valid) s

theorem lpqOrder10Cert1474_real_primal_bound (x : Fin lpqOrder10Cert1474.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1474 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1474 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1474 lpqOrder10Cert1474_valid x h

def lpqOrder10Cert1475 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3935,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 6, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 4, 6, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 7, 8, 8, 9, 1, 1, 1, 3, 7, 7, 2, 8, 8, 9, 0, 2, 0, 3, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 4, 8, 8, 7, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 8, 8, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1475_valid : lpqSparseCertificateCheck lpqOrder10Cert1475 = true := by
  decide +kernel

theorem lpqOrder10Cert1475_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1475 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1475_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1475.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1475 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1475 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1475 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1475 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1475 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1475 lpqOrder10Cert1475_semantic_valid) s

theorem lpqOrder10Cert1475_real_primal_bound (x : Fin lpqOrder10Cert1475.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1475 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1475 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1475 lpqOrder10Cert1475_valid x h

def lpqOrder10Cert1476 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3936,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 5, 2, 2, 0, 4, 4, 4, 3, 1, 3, 5, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 5, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 1, 0, 3, 7, 7, 2, 8, 8, 8, 0, 2, 0, 3, 8, 6, 7, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 8, 6, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1476_valid : lpqSparseCertificateCheck lpqOrder10Cert1476 = true := by
  decide +kernel

theorem lpqOrder10Cert1476_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1476 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1476_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1476.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1476 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1476 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1476 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1476 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1476 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1476 lpqOrder10Cert1476_semantic_valid) s

theorem lpqOrder10Cert1476_real_primal_bound (x : Fin lpqOrder10Cert1476.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1476 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1476 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1476 lpqOrder10Cert1476_valid x h

def lpqOrder10Cert1477 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3937,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 1, 1, 3, 7, 7, 2, 8, 8, 8, 0, 2, 0, 3, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 8, 8, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1477_valid : lpqSparseCertificateCheck lpqOrder10Cert1477 = true := by
  decide +kernel

theorem lpqOrder10Cert1477_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1477 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1477_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1477.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1477 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1477 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1477 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1477 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1477 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1477 lpqOrder10Cert1477_semantic_valid) s

theorem lpqOrder10Cert1477_real_primal_bound (x : Fin lpqOrder10Cert1477.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1477 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1477 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1477 lpqOrder10Cert1477_valid x h

def lpqOrder10Cert1478 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3939,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 2, 5, 5, 3, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 3, 6, 1, 7, 8, 9, 9, 1, 1, 1, 3, 7, 7, 2, 8, 9, 9, 0, 2, 2, 3, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 8, 8, 8, 9, 4, 9, 0, 0, 3, 4, 8, 8, 8, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 3, 7, 7, 7, 8, 9, 9, 0, 7, 0, 3, 8, 8, 8, 8, 9, 9, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1478_valid : lpqSparseCertificateCheck lpqOrder10Cert1478 = true := by
  decide +kernel

theorem lpqOrder10Cert1478_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1478 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1478_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1478.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1478 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1478 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1478 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1478 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1478 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1478 lpqOrder10Cert1478_semantic_valid) s

theorem lpqOrder10Cert1478_real_primal_bound (x : Fin lpqOrder10Cert1478.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1478 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1478 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1478 lpqOrder10Cert1478_valid x h

def lpqOrder10Cert1479 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3940,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 4, 6, 1, 1, 3, 5, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 6, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 7, 8, 8, 9, 1, 1, 0, 3, 7, 7, 2, 8, 8, 9, 0, 2, 2, 3, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 8, 6, 8, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 6, 8, 8, 8, 9, 0, 0, 8, 3, 8, 6, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1479_valid : lpqSparseCertificateCheck lpqOrder10Cert1479 = true := by
  decide +kernel

theorem lpqOrder10Cert1479_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1479 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1479_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1479.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1479 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1479 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1479 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1479 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1479 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1479 lpqOrder10Cert1479_semantic_valid) s

theorem lpqOrder10Cert1479_real_primal_bound (x : Fin lpqOrder10Cert1479.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1479 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1479 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1479 lpqOrder10Cert1479_valid x h

def lpqOrder10Cert1480 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3941,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 7, 8, 8, 9, 1, 1, 1, 3, 7, 7, 2, 8, 8, 9, 0, 2, 2, 3, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 8, 8, 8, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1480_valid : lpqSparseCertificateCheck lpqOrder10Cert1480 = true := by
  decide +kernel

theorem lpqOrder10Cert1480_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1480 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1480_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1480.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1480 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1480 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1480 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1480 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1480 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1480 lpqOrder10Cert1480_semantic_valid) s

theorem lpqOrder10Cert1480_real_primal_bound (x : Fin lpqOrder10Cert1480.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1480 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1480 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1480 lpqOrder10Cert1480_valid x h

def lpqOrder10Cert1481 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3942,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 5, 2, 0, 2, 4, 4, 4, 1, 1, 3, 5, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 4, 4, 2, 0, 2, 2, 5, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 6, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 5, 5, 3, 1, 1, 1, 6, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 2, 3, 6, 1, 7, 8, 8, 8, 1, 1, 2, 3, 7, 7, 2, 8, 8, 8, 0, 2, 2, 3, 7, 7, 8, 3, 8, 8, 0, 2, 3, 3, 7, 7, 8, 8, 4, 8, 0, 2, 4, 4, 7, 7, 8, 8, 8, 5, 0, 2, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 2, 3, 7, 7, 7, 8, 8, 8, 0, 7, 2, 3, 7, 7, 8, 8, 8, 8, 0, 2, 8, 3, 7, 7, 8, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1481_valid : lpqSparseCertificateCheck lpqOrder10Cert1481 = true := by
  decide +kernel

theorem lpqOrder10Cert1481_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1481 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1481_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1481.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1481 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1481 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1481 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1481 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1481 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1481 lpqOrder10Cert1481_semantic_valid) s

theorem lpqOrder10Cert1481_real_primal_bound (x : Fin lpqOrder10Cert1481.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1481 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1481 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1481 lpqOrder10Cert1481_valid x h

def lpqOrder10Cert1482 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3943,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 5, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 5, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 1, 0, 3, 7, 7, 2, 8, 8, 8, 0, 2, 2, 3, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 6, 8, 8, 8, 8, 0, 0, 8, 3, 8, 6, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1482_valid : lpqSparseCertificateCheck lpqOrder10Cert1482 = true := by
  decide +kernel

theorem lpqOrder10Cert1482_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1482 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1482_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1482.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1482 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1482 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1482 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1482 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1482 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1482 lpqOrder10Cert1482_semantic_valid) s

theorem lpqOrder10Cert1482_real_primal_bound (x : Fin lpqOrder10Cert1482.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1482 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1482 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1482 lpqOrder10Cert1482_valid x h

def lpqOrder10Cert1483 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3944,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 1, 1, 3, 7, 7, 2, 8, 8, 8, 0, 2, 2, 3, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1483_valid : lpqSparseCertificateCheck lpqOrder10Cert1483 = true := by
  decide +kernel

theorem lpqOrder10Cert1483_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1483 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1483_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1483.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1483 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1483 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1483 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1483 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1483 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1483 lpqOrder10Cert1483_semantic_valid) s

theorem lpqOrder10Cert1483_real_primal_bound (x : Fin lpqOrder10Cert1483.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1483 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1483 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1483 lpqOrder10Cert1483_valid x h

def lpqOrder10Cert1484 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3945,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 5, 1, 1, 2, 4, 2, 0, 2, 3, 3, 5, 1, 1, 2, 4, 2, 2, 0, 5, 5, 7, 3, 1, 4, 6, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 5, 5, 7, 2, 2, 0, 4, 6, 3, 1, 1, 1, 3, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 4, 4, 6, 2, 0, 3, 5, 2, 2, 4, 1, 1, 3, 1, 3, 0, 2, 4, 4, 6, 1, 1, 1, 3, 5, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 3, 6, 1, 7, 8, 8, 9, 1, 1, 6, 3, 7, 7, 2, 8, 8, 9, 0, 2, 6, 3, 6, 6, 7, 3, 8, 9, 8, 0, 3, 3, 6, 6, 7, 8, 4, 9, 8, 0, 4, 4, 6, 6, 7, 9, 9, 5, 8, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 3, 7, 7, 7, 8, 8, 9, 0, 7, 6, 3, 6, 6, 7, 8, 8, 9, 8, 0, 8, 3, 6, 6, 7, 9, 9, 9, 8, 0, 3, 9],
  demands := [(0, 9), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 49],
  dualCuts := [(412, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1484_valid : lpqSparseCertificateCheck lpqOrder10Cert1484 = true := by
  decide +kernel

theorem lpqOrder10Cert1484_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1484 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1484_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1484.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1484 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1484 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1484 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1484 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1484 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1484 lpqOrder10Cert1484_semantic_valid) s

theorem lpqOrder10Cert1484_real_primal_bound (x : Fin lpqOrder10Cert1484.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1484 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1484 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1484 lpqOrder10Cert1484_valid x h

def lpqOrder10Cert1485 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3946,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 5, 5, 5, 3, 1, 4, 6, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 4, 2, 0, 3, 5, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 4, 4, 6, 1, 1, 1, 3, 5, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 3, 6, 1, 7, 8, 8, 8, 1, 1, 6, 3, 7, 7, 2, 8, 8, 8, 0, 2, 6, 3, 6, 6, 7, 3, 8, 8, 8, 0, 3, 3, 6, 6, 7, 8, 4, 8, 8, 0, 4, 4, 6, 6, 7, 8, 8, 5, 8, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 3, 7, 7, 7, 8, 8, 8, 0, 7, 6, 3, 6, 6, 7, 8, 8, 8, 8, 0, 8, 3, 6, 6, 7, 9, 9, 9, 8, 0, 3, 9],
  demands := [(0, 9), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1485_valid : lpqSparseCertificateCheck lpqOrder10Cert1485 = true := by
  decide +kernel

theorem lpqOrder10Cert1485_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1485 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1485_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1485.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1485 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1485 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1485 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1485 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1485 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1485 lpqOrder10Cert1485_semantic_valid) s

theorem lpqOrder10Cert1485_real_primal_bound (x : Fin lpqOrder10Cert1485.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1485 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1485 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1485 lpqOrder10Cert1485_valid x h

def lpqOrder10Cert1486 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3949,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 2, 1, 2, 4, 1, 2, 0, 3, 3, 3, 2, 1, 2, 4, 1, 3, 3, 0, 2, 2, 3, 4, 1, 1, 2, 3, 3, 2, 0, 2, 3, 4, 1, 1, 2, 3, 3, 2, 2, 0, 3, 4, 1, 1, 2, 2, 2, 3, 3, 3, 0, 3, 2, 4, 1, 1, 1, 4, 4, 4, 3, 0, 3, 5, 2, 2, 2, 1, 1, 1, 2, 3, 0, 2, 1, 4, 4, 1, 1, 1, 4, 5, 2, 0, 3, 1, 1, 2, 2, 2, 1, 2, 1, 3, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 9, 2, 0, 6, 1, 7, 7, 7, 9, 1, 9, 2, 1, 9, 9, 2, 7, 7, 9, 0, 2, 2, 7, 9, 9, 7, 3, 7, 9, 0, 3, 3, 7, 9, 9, 7, 7, 4, 9, 0, 4, 4, 7, 9, 9, 7, 7, 7, 5, 0, 9, 2, 5, 6, 6, 7, 7, 7, 9, 6, 9, 2, 0, 9, 9, 7, 7, 7, 9, 0, 7, 2, 7, 9, 9, 8, 8, 8, 9, 0, 2, 8, 7, 9, 9, 7, 7, 7, 9, 0, 9, 2, 9],
  demands := [(0, 8), (1, 8), (2, 6), (3, 6), (4, 6), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1486_valid : lpqSparseCertificateCheck lpqOrder10Cert1486 = true := by
  decide +kernel

theorem lpqOrder10Cert1486_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1486 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1486_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1486.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1486 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1486 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1486 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1486 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1486 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1486 lpqOrder10Cert1486_semantic_valid) s

theorem lpqOrder10Cert1486_real_primal_bound (x : Fin lpqOrder10Cert1486.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1486 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1486 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1486 lpqOrder10Cert1486_valid x h

def lpqOrder10Cert1487 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3950,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 4, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 3, 6, 1, 7, 8, 8, 8, 1, 1, 6, 3, 7, 7, 2, 8, 8, 8, 0, 2, 7, 3, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 3, 7, 7, 7, 8, 8, 8, 0, 7, 7, 3, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 6, 6, 7, 9, 9, 9, 8, 8, 3, 9],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1487_valid : lpqSparseCertificateCheck lpqOrder10Cert1487 = true := by
  decide +kernel

theorem lpqOrder10Cert1487_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1487 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1487_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1487.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1487 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1487 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1487 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1487 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1487 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1487 lpqOrder10Cert1487_semantic_valid) s

theorem lpqOrder10Cert1487_real_primal_bound (x : Fin lpqOrder10Cert1487.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1487 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1487 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1487 lpqOrder10Cert1487_valid x h

end Erdos23
