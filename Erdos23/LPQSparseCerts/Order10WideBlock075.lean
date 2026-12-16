module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3600 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10484,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 2, 5, 1, 8, 8, 8, 1, 0, 0, 1, 2, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 2, 6, 5, 6, 6, 7, 0, 6, 0, 0, 2, 7, 5, 7, 6, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 8, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3600_valid : lpqSparseCertificateCheck lpqOrder10Cert3600 = true := by
  decide +kernel

theorem lpqOrder10Cert3600_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3600 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3600_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3600.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3600 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3600 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3600 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3600 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3600 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3600 lpqOrder10Cert3600_semantic_valid) s

theorem lpqOrder10Cert3600_real_primal_bound (x : Fin lpqOrder10Cert3600.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3600 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3600 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3600 lpqOrder10Cert3600_valid x h

def lpqOrder10Cert3601 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10486,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 7, 7, 8, 2, 0, 0, 0, 7, 7, 6, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 6, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3601_valid : lpqSparseCertificateCheck lpqOrder10Cert3601 = true := by
  decide +kernel

theorem lpqOrder10Cert3601_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3601 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3601_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3601.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3601 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3601 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3601 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3601 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3601 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3601 lpqOrder10Cert3601_semantic_valid) s

theorem lpqOrder10Cert3601_real_primal_bound (x : Fin lpqOrder10Cert3601.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3601 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3601 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3601 lpqOrder10Cert3601_valid x h

def lpqOrder10Cert3602 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10487,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 0, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 9, 5, 9, 6, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3602_valid : lpqSparseCertificateCheck lpqOrder10Cert3602 = true := by
  decide +kernel

theorem lpqOrder10Cert3602_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3602 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3602_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3602.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3602 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3602 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3602 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3602 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3602 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3602 lpqOrder10Cert3602_semantic_valid) s

theorem lpqOrder10Cert3602_real_primal_bound (x : Fin lpqOrder10Cert3602.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3602 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3602 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3602 lpqOrder10Cert3602_valid x h

def lpqOrder10Cert3603 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10488,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 5, 7, 6, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3603_valid : lpqSparseCertificateCheck lpqOrder10Cert3603 = true := by
  decide +kernel

theorem lpqOrder10Cert3603_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3603 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3603_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3603.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3603 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3603 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3603 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3603 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3603 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3603 lpqOrder10Cert3603_semantic_valid) s

theorem lpqOrder10Cert3603_real_primal_bound (x : Fin lpqOrder10Cert3603.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3603 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3603 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3603 lpqOrder10Cert3603_valid x h

def lpqOrder10Cert3604 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10489,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 5, 7, 6, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3604_valid : lpqSparseCertificateCheck lpqOrder10Cert3604 = true := by
  decide +kernel

theorem lpqOrder10Cert3604_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3604 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3604_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3604.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3604 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3604 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3604 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3604 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3604 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3604 lpqOrder10Cert3604_semantic_valid) s

theorem lpqOrder10Cert3604_real_primal_bound (x : Fin lpqOrder10Cert3604.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3604 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3604 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3604 lpqOrder10Cert3604_valid x h

def lpqOrder10Cert3605 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10499,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 0, 1, 0, 0, 1, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 7, 7, 7, 9, 4, 0, 1, 4, 0, 4, 5, 7, 7, 8, 7, 5, 1, 0, 0, 1, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 8, 7, 0, 1, 7, 0, 1, 8, 8, 8, 8, 7, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3605_valid : lpqSparseCertificateCheck lpqOrder10Cert3605 = true := by
  decide +kernel

theorem lpqOrder10Cert3605_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3605 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3605_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3605.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3605 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3605 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3605 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3605 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3605 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3605 lpqOrder10Cert3605_semantic_valid) s

theorem lpqOrder10Cert3605_real_primal_bound (x : Fin lpqOrder10Cert3605.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3605 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3605 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3605 lpqOrder10Cert3605_valid x h

def lpqOrder10Cert3606 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10500,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 7, 8, 7, 1, 2, 1, 1, 0, 7, 7, 2, 6, 7, 0, 2, 2, 2, 2, 8, 8, 6, 3, 9, 0, 3, 2, 3, 3, 7, 7, 7, 9, 4, 0, 2, 4, 0, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 2, 7, 7, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 7, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3606_valid : lpqSparseCertificateCheck lpqOrder10Cert3606 = true := by
  decide +kernel

theorem lpqOrder10Cert3606_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3606 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3606_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3606.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3606 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3606 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3606 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3606 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3606 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3606 lpqOrder10Cert3606_semantic_valid) s

theorem lpqOrder10Cert3606_real_primal_bound (x : Fin lpqOrder10Cert3606.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3606 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3606 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3606 lpqOrder10Cert3606_valid x h

def lpqOrder10Cert3607 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10501,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 9, 0, 3, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 2, 8, 8, 8, 6, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3607_valid : lpqSparseCertificateCheck lpqOrder10Cert3607 = true := by
  decide +kernel

theorem lpqOrder10Cert3607_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3607 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3607_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3607.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3607 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3607 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3607 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3607 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3607 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3607 lpqOrder10Cert3607_semantic_valid) s

theorem lpqOrder10Cert3607_real_primal_bound (x : Fin lpqOrder10Cert3607.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3607 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3607 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3607 lpqOrder10Cert3607_valid x h

def lpqOrder10Cert3608 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10502,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 1, 6, 5, 6, 6, 8, 0, 6, 0, 0, 2, 7, 7, 7, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 7, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3608_valid : lpqSparseCertificateCheck lpqOrder10Cert3608 = true := by
  decide +kernel

theorem lpqOrder10Cert3608_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3608 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3608_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3608.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3608 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3608 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3608 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3608 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3608 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3608 lpqOrder10Cert3608_semantic_valid) s

theorem lpqOrder10Cert3608_real_primal_bound (x : Fin lpqOrder10Cert3608.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3608 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3608 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3608 lpqOrder10Cert3608_valid x h

def lpqOrder10Cert3609 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10503,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 1, 5, 1, 7, 7, 9, 1, 0, 1, 0, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 1, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 9, 1, 2, 7, 2, 1, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 5, 9, 9, 9, 9, 1, 2, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3609_valid : lpqSparseCertificateCheck lpqOrder10Cert3609 = true := by
  decide +kernel

theorem lpqOrder10Cert3609_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3609 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3609_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3609.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3609 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3609 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3609 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3609 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3609 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3609 lpqOrder10Cert3609_semantic_valid) s

theorem lpqOrder10Cert3609_real_primal_bound (x : Fin lpqOrder10Cert3609.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3609 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3609 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3609 lpqOrder10Cert3609_valid x h

def lpqOrder10Cert3610 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10504,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 0, 2, 6, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 8, 7, 1, 2, 7, 1, 1, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3610_valid : lpqSparseCertificateCheck lpqOrder10Cert3610 = true := by
  decide +kernel

theorem lpqOrder10Cert3610_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3610 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3610_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3610.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3610 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3610 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3610 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3610 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3610 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3610 lpqOrder10Cert3610_semantic_valid) s

theorem lpqOrder10Cert3610_real_primal_bound (x : Fin lpqOrder10Cert3610.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3610 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3610 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3610 lpqOrder10Cert3610_valid x h

def lpqOrder10Cert3611 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10505,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 1, 0, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 0, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 9, 0, 3, 2, 3, 3, 9, 7, 7, 9, 4, 1, 2, 4, 1, 4, 5, 5, 6, 6, 9, 5, 0, 1, 0, 0, 6, 5, 6, 6, 9, 0, 6, 2, 0, 0, 5, 7, 7, 8, 7, 1, 2, 7, 1, 2, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3611_valid : lpqSparseCertificateCheck lpqOrder10Cert3611 = true := by
  decide +kernel

theorem lpqOrder10Cert3611_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3611 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3611_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3611.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3611 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3611 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3611 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3611 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3611 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3611 lpqOrder10Cert3611_semantic_valid) s

theorem lpqOrder10Cert3611_real_primal_bound (x : Fin lpqOrder10Cert3611.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3611 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3611 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3611 lpqOrder10Cert3611_valid x h

def lpqOrder10Cert3612 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10506,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 1, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 2, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 1, 1, 6, 5, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 7, 7, 8, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 7, 9, 1, 2, 1, 1, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3612_valid : lpqSparseCertificateCheck lpqOrder10Cert3612 = true := by
  decide +kernel

theorem lpqOrder10Cert3612_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3612 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3612_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3612.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3612 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3612 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3612 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3612 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3612 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3612 lpqOrder10Cert3612_semantic_valid) s

theorem lpqOrder10Cert3612_real_primal_bound (x : Fin lpqOrder10Cert3612.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3612 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3612 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3612 lpqOrder10Cert3612_valid x h

def lpqOrder10Cert3613 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10507,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 9, 7, 1, 0, 1, 0, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 9, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 9, 7, 1, 2, 7, 2, 1, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3613_valid : lpqSparseCertificateCheck lpqOrder10Cert3613 = true := by
  decide +kernel

theorem lpqOrder10Cert3613_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3613 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3613_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3613.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3613 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3613 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3613 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3613 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3613 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3613 lpqOrder10Cert3613_semantic_valid) s

theorem lpqOrder10Cert3613_real_primal_bound (x : Fin lpqOrder10Cert3613.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3613 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3613 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3613 lpqOrder10Cert3613_valid x h

def lpqOrder10Cert3614 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10508,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 8, 7, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3614_valid : lpqSparseCertificateCheck lpqOrder10Cert3614 = true := by
  decide +kernel

theorem lpqOrder10Cert3614_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3614 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3614_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3614.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3614 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3614 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3614 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3614 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3614 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3614 lpqOrder10Cert3614_semantic_valid) s

theorem lpqOrder10Cert3614_real_primal_bound (x : Fin lpqOrder10Cert3614.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3614 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3614 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3614 lpqOrder10Cert3614_valid x h

def lpqOrder10Cert3615 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10511,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 5, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 6, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3615_valid : lpqSparseCertificateCheck lpqOrder10Cert3615 = true := by
  decide +kernel

theorem lpqOrder10Cert3615_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3615 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3615_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3615.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3615 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3615 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3615 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3615 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3615 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3615 lpqOrder10Cert3615_semantic_valid) s

theorem lpqOrder10Cert3615_real_primal_bound (x : Fin lpqOrder10Cert3615.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3615 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3615 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3615 lpqOrder10Cert3615_valid x h

def lpqOrder10Cert3616 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10512,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3616_valid : lpqSparseCertificateCheck lpqOrder10Cert3616 = true := by
  decide +kernel

theorem lpqOrder10Cert3616_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3616 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3616_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3616.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3616 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3616 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3616 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3616 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3616 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3616 lpqOrder10Cert3616_semantic_valid) s

theorem lpqOrder10Cert3616_real_primal_bound (x : Fin lpqOrder10Cert3616.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3616 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3616 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3616 lpqOrder10Cert3616_valid x h

def lpqOrder10Cert3617 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10513,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 0, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 6, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3617_valid : lpqSparseCertificateCheck lpqOrder10Cert3617 = true := by
  decide +kernel

theorem lpqOrder10Cert3617_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3617 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3617_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3617.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3617 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3617 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3617 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3617 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3617 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3617 lpqOrder10Cert3617_semantic_valid) s

theorem lpqOrder10Cert3617_real_primal_bound (x : Fin lpqOrder10Cert3617.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3617 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3617 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3617 lpqOrder10Cert3617_valid x h

def lpqOrder10Cert3618 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10514,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 7, 7, 6, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3618_valid : lpqSparseCertificateCheck lpqOrder10Cert3618 = true := by
  decide +kernel

theorem lpqOrder10Cert3618_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3618 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3618_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3618.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3618 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3618 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3618 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3618 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3618 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3618 lpqOrder10Cert3618_semantic_valid) s

theorem lpqOrder10Cert3618_real_primal_bound (x : Fin lpqOrder10Cert3618.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3618 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3618 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3618 lpqOrder10Cert3618_valid x h

def lpqOrder10Cert3619 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10516,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 5, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3619_valid : lpqSparseCertificateCheck lpqOrder10Cert3619 = true := by
  decide +kernel

theorem lpqOrder10Cert3619_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3619 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3619_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3619.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3619 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3619 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3619 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3619 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3619 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3619 lpqOrder10Cert3619_semantic_valid) s

theorem lpqOrder10Cert3619_real_primal_bound (x : Fin lpqOrder10Cert3619.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3619 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3619 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3619 lpqOrder10Cert3619_valid x h

def lpqOrder10Cert3620 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10517,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 0, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3620_valid : lpqSparseCertificateCheck lpqOrder10Cert3620 = true := by
  decide +kernel

theorem lpqOrder10Cert3620_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3620 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3620_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3620.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3620 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3620 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3620 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3620 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3620 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3620 lpqOrder10Cert3620_semantic_valid) s

theorem lpqOrder10Cert3620_real_primal_bound (x : Fin lpqOrder10Cert3620.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3620 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3620 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3620 lpqOrder10Cert3620_valid x h

def lpqOrder10Cert3621 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10518,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3621_valid : lpqSparseCertificateCheck lpqOrder10Cert3621 = true := by
  decide +kernel

theorem lpqOrder10Cert3621_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3621 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3621_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3621.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3621 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3621 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3621 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3621 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3621 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3621 lpqOrder10Cert3621_semantic_valid) s

theorem lpqOrder10Cert3621_real_primal_bound (x : Fin lpqOrder10Cert3621.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3621 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3621 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3621 lpqOrder10Cert3621_valid x h

def lpqOrder10Cert3622 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10519,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3622_valid : lpqSparseCertificateCheck lpqOrder10Cert3622 = true := by
  decide +kernel

theorem lpqOrder10Cert3622_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3622 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3622_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3622.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3622 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3622 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3622 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3622 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3622 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3622 lpqOrder10Cert3622_semantic_valid) s

theorem lpqOrder10Cert3622_real_primal_bound (x : Fin lpqOrder10Cert3622.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3622 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3622 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3622 lpqOrder10Cert3622_valid x h

def lpqOrder10Cert3623 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10520,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3623_valid : lpqSparseCertificateCheck lpqOrder10Cert3623 = true := by
  decide +kernel

theorem lpqOrder10Cert3623_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3623 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3623_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3623.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3623 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3623 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3623 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3623 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3623 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3623 lpqOrder10Cert3623_semantic_valid) s

theorem lpqOrder10Cert3623_real_primal_bound (x : Fin lpqOrder10Cert3623.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3623 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3623 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3623 lpqOrder10Cert3623_valid x h

def lpqOrder10Cert3624 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10521,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3624_valid : lpqSparseCertificateCheck lpqOrder10Cert3624 = true := by
  decide +kernel

theorem lpqOrder10Cert3624_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3624 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3624_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3624.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3624 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3624 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3624 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3624 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3624 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3624 lpqOrder10Cert3624_semantic_valid) s

theorem lpqOrder10Cert3624_real_primal_bound (x : Fin lpqOrder10Cert3624.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3624 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3624 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3624 lpqOrder10Cert3624_valid x h

def lpqOrder10Cert3625 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10525,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 1, 1, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 7, 6, 3, 7, 0, 3, 3, 3, 3, 9, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 9, 5, 0, 1, 1, 0, 6, 5, 6, 6, 9, 0, 6, 2, 2, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3625_valid : lpqSparseCertificateCheck lpqOrder10Cert3625 = true := by
  decide +kernel

theorem lpqOrder10Cert3625_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3625 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3625_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3625.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3625 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3625 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3625 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3625 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3625 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3625 lpqOrder10Cert3625_semantic_valid) s

theorem lpqOrder10Cert3625_real_primal_bound (x : Fin lpqOrder10Cert3625.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3625 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3625 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3625 lpqOrder10Cert3625_valid x h

def lpqOrder10Cert3626 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10526,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 7, 6, 3, 7, 0, 3, 3, 3, 3, 8, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3626_valid : lpqSparseCertificateCheck lpqOrder10Cert3626 = true := by
  decide +kernel

theorem lpqOrder10Cert3626_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3626 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3626_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3626.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3626 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3626 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3626 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3626 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3626 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3626 lpqOrder10Cert3626_semantic_valid) s

theorem lpqOrder10Cert3626_real_primal_bound (x : Fin lpqOrder10Cert3626.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3626 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3626 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3626 lpqOrder10Cert3626_valid x h

def lpqOrder10Cert3627 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10532,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 0, 0, 0, 0, 0, 6, 1, 6, 6, 8, 0, 1, 1, 1, 1, 6, 6, 2, 6, 8, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 6, 8, 5, 0, 0, 0, 0, 6, 6, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3627_valid : lpqSparseCertificateCheck lpqOrder10Cert3627 = true := by
  decide +kernel

theorem lpqOrder10Cert3627_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3627 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3627_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3627.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3627 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3627 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3627 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3627 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3627 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3627 lpqOrder10Cert3627_semantic_valid) s

theorem lpqOrder10Cert3627_real_primal_bound (x : Fin lpqOrder10Cert3627.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3627 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3627 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3627 lpqOrder10Cert3627_valid x h

def lpqOrder10Cert3628 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10533,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3628_valid : lpqSparseCertificateCheck lpqOrder10Cert3628 = true := by
  decide +kernel

theorem lpqOrder10Cert3628_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3628 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3628_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3628.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3628 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3628 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3628 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3628 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3628 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3628 lpqOrder10Cert3628_semantic_valid) s

theorem lpqOrder10Cert3628_real_primal_bound (x : Fin lpqOrder10Cert3628.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3628 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3628 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3628 lpqOrder10Cert3628_valid x h

def lpqOrder10Cert3629 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10534,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 5, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3629_valid : lpqSparseCertificateCheck lpqOrder10Cert3629 = true := by
  decide +kernel

theorem lpqOrder10Cert3629_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3629 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3629_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3629.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3629 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3629 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3629 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3629 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3629 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3629 lpqOrder10Cert3629_semantic_valid) s

theorem lpqOrder10Cert3629_real_primal_bound (x : Fin lpqOrder10Cert3629.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3629 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3629 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3629 lpqOrder10Cert3629_valid x h

def lpqOrder10Cert3630 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10535,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 6, 6, 8, 1, 1, 1, 1, 1, 6, 6, 2, 6, 8, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 6, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3630_valid : lpqSparseCertificateCheck lpqOrder10Cert3630 = true := by
  decide +kernel

theorem lpqOrder10Cert3630_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3630 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3630_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3630.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3630 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3630 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3630 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3630 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3630 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3630 lpqOrder10Cert3630_semantic_valid) s

theorem lpqOrder10Cert3630_real_primal_bound (x : Fin lpqOrder10Cert3630.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3630 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3630 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3630 lpqOrder10Cert3630_valid x h

def lpqOrder10Cert3631 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10536,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 6, 6, 7, 1, 1, 1, 1, 1, 6, 6, 2, 6, 7, 0, 2, 2, 2, 0, 6, 6, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3631_valid : lpqSparseCertificateCheck lpqOrder10Cert3631 = true := by
  decide +kernel

theorem lpqOrder10Cert3631_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3631 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3631_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3631.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3631 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3631 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3631 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3631 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3631 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3631 lpqOrder10Cert3631_semantic_valid) s

theorem lpqOrder10Cert3631_real_primal_bound (x : Fin lpqOrder10Cert3631.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3631 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3631 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3631 lpqOrder10Cert3631_valid x h

def lpqOrder10Cert3632 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10537,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 6, 6, 7, 1, 1, 1, 1, 1, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3632_valid : lpqSparseCertificateCheck lpqOrder10Cert3632 = true := by
  decide +kernel

theorem lpqOrder10Cert3632_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3632 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3632_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3632.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3632 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3632 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3632 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3632 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3632 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3632 lpqOrder10Cert3632_semantic_valid) s

theorem lpqOrder10Cert3632_real_primal_bound (x : Fin lpqOrder10Cert3632.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3632 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3632 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3632 lpqOrder10Cert3632_valid x h

def lpqOrder10Cert3633 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10538,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 1, 1, 6, 6, 6, 7, 8, 0, 6, 0, 1, 1, 7, 7, 7, 7, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3633_valid : lpqSparseCertificateCheck lpqOrder10Cert3633 = true := by
  decide +kernel

theorem lpqOrder10Cert3633_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3633 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3633_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3633.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3633 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3633 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3633 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3633 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3633 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3633 lpqOrder10Cert3633_semantic_valid) s

theorem lpqOrder10Cert3633_real_primal_bound (x : Fin lpqOrder10Cert3633.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3633 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3633 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3633 lpqOrder10Cert3633_valid x h

def lpqOrder10Cert3634 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10539,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 1, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 1, 1, 6, 5, 6, 7, 8, 0, 6, 0, 2, 2, 7, 7, 7, 7, 8, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3634_valid : lpqSparseCertificateCheck lpqOrder10Cert3634 = true := by
  decide +kernel

theorem lpqOrder10Cert3634_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3634 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3634_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3634.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3634 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3634 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3634 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3634 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3634 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3634 lpqOrder10Cert3634_semantic_valid) s

theorem lpqOrder10Cert3634_real_primal_bound (x : Fin lpqOrder10Cert3634.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3634 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3634 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3634 lpqOrder10Cert3634_valid x h

def lpqOrder10Cert3635 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10540,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 2, 5, 1, 6, 7, 7, 1, 1, 1, 1, 2, 6, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 9, 7, 4, 0, 0, 4, 0, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 2, 6, 6, 6, 7, 7, 0, 6, 0, 0, 2, 7, 7, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 7, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3635_valid : lpqSparseCertificateCheck lpqOrder10Cert3635 = true := by
  decide +kernel

theorem lpqOrder10Cert3635_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3635 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3635_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3635.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3635 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3635 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3635 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3635 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3635 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3635 lpqOrder10Cert3635_semantic_valid) s

theorem lpqOrder10Cert3635_real_primal_bound (x : Fin lpqOrder10Cert3635.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3635 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3635 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3635 lpqOrder10Cert3635_valid x h

def lpqOrder10Cert3636 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10541,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 2, 5, 1, 6, 7, 8, 1, 1, 1, 1, 2, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 2, 6, 6, 6, 7, 8, 0, 6, 0, 0, 2, 7, 7, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3636_valid : lpqSparseCertificateCheck lpqOrder10Cert3636 = true := by
  decide +kernel

theorem lpqOrder10Cert3636_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3636 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3636_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3636.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3636 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3636 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3636 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3636 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3636 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3636 lpqOrder10Cert3636_semantic_valid) s

theorem lpqOrder10Cert3636_real_primal_bound (x : Fin lpqOrder10Cert3636.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3636 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3636 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3636 lpqOrder10Cert3636_valid x h

def lpqOrder10Cert3637 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10542,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 1, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 2, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 1, 1, 6, 5, 6, 6, 8, 0, 6, 0, 2, 2, 7, 5, 7, 7, 8, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 5, 9, 9, 9, 9, 1, 2, 2, 1, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3637_valid : lpqSparseCertificateCheck lpqOrder10Cert3637 = true := by
  decide +kernel

theorem lpqOrder10Cert3637_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3637 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3637_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3637.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3637 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3637 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3637 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3637 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3637 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3637 lpqOrder10Cert3637_semantic_valid) s

theorem lpqOrder10Cert3637_real_primal_bound (x : Fin lpqOrder10Cert3637.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3637 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3637 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3637 lpqOrder10Cert3637_valid x h

def lpqOrder10Cert3638 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10543,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 2, 5, 1, 6, 7, 7, 1, 1, 1, 1, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 2, 6, 6, 6, 7, 7, 0, 6, 0, 0, 2, 7, 7, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3638_valid : lpqSparseCertificateCheck lpqOrder10Cert3638 = true := by
  decide +kernel

theorem lpqOrder10Cert3638_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3638 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3638_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3638.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3638 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3638 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3638 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3638 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3638 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3638 lpqOrder10Cert3638_semantic_valid) s

theorem lpqOrder10Cert3638_real_primal_bound (x : Fin lpqOrder10Cert3638.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3638 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3638 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3638 lpqOrder10Cert3638_valid x h

def lpqOrder10Cert3639 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10544,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0, 3, 1, 3, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 9, 0, 2, 0, 0, 0, 5, 1, 7, 8, 9, 1, 2, 1, 1, 0, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 8, 8, 6, 3, 6, 0, 3, 2, 3, 3, 9, 7, 6, 6, 4, 0, 4, 2, 2, 4, 5, 5, 7, 8, 9, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 8, 9, 0, 2, 7, 0, 0, 8, 8, 8, 8, 9, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3639_valid : lpqSparseCertificateCheck lpqOrder10Cert3639 = true := by
  decide +kernel

theorem lpqOrder10Cert3639_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3639 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3639_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3639.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3639 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3639 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3639 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3639 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3639 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3639 lpqOrder10Cert3639_semantic_valid) s

theorem lpqOrder10Cert3639_real_primal_bound (x : Fin lpqOrder10Cert3639.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3639 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3639 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3639 lpqOrder10Cert3639_valid x h

def lpqOrder10Cert3640 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10545,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 2, 5, 1, 6, 8, 8, 1, 1, 0, 1, 2, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 2, 6, 6, 6, 7, 7, 0, 6, 0, 0, 2, 7, 5, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3640_valid : lpqSparseCertificateCheck lpqOrder10Cert3640 = true := by
  decide +kernel

theorem lpqOrder10Cert3640_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3640 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3640_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3640.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3640 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3640 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3640 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3640 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3640 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3640 lpqOrder10Cert3640_semantic_valid) s

theorem lpqOrder10Cert3640_real_primal_bound (x : Fin lpqOrder10Cert3640.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3640 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3640 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3640 lpqOrder10Cert3640_valid x h

def lpqOrder10Cert3641 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10546,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 2, 5, 1, 6, 7, 7, 1, 1, 1, 1, 2, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 2, 6, 6, 6, 7, 7, 0, 6, 0, 0, 2, 7, 7, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3641_valid : lpqSparseCertificateCheck lpqOrder10Cert3641 = true := by
  decide +kernel

theorem lpqOrder10Cert3641_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3641 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3641_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3641.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3641 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3641 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3641 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3641 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3641 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3641 lpqOrder10Cert3641_semantic_valid) s

theorem lpqOrder10Cert3641_real_primal_bound (x : Fin lpqOrder10Cert3641.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3641 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3641 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3641 lpqOrder10Cert3641_valid x h

def lpqOrder10Cert3642 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10550,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 1, 1, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 0, 9, 9, 6, 9, 9, 0, 1, 1, 0, 9],
  demands := [(0, 2), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3642_valid : lpqSparseCertificateCheck lpqOrder10Cert3642 = true := by
  decide +kernel

theorem lpqOrder10Cert3642_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3642 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3642_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3642.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3642 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3642 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3642 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3642 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3642 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3642 lpqOrder10Cert3642_semantic_valid) s

theorem lpqOrder10Cert3642_real_primal_bound (x : Fin lpqOrder10Cert3642.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3642 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3642 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3642 lpqOrder10Cert3642_valid x h

def lpqOrder10Cert3643 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10551,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 3, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 3, 3, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 3, 3, 7, 5, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 7, 8, 8, 0, 3, 0, 8, 0, 9, 9, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(1, 2), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3643_valid : lpqSparseCertificateCheck lpqOrder10Cert3643 = true := by
  decide +kernel

theorem lpqOrder10Cert3643_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3643 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3643_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3643.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3643 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3643 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3643 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3643 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3643 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3643 lpqOrder10Cert3643_semantic_valid) s

theorem lpqOrder10Cert3643_real_primal_bound (x : Fin lpqOrder10Cert3643.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3643 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3643 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3643 lpqOrder10Cert3643_valid x h

def lpqOrder10Cert3644 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10552,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 2, 5, 1, 7, 7, 8, 1, 0, 1, 1, 2, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 2, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 8, 1, 2, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3644_valid : lpqSparseCertificateCheck lpqOrder10Cert3644 = true := by
  decide +kernel

theorem lpqOrder10Cert3644_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3644 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3644_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3644.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3644 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3644 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3644 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3644 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3644 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3644 lpqOrder10Cert3644_semantic_valid) s

theorem lpqOrder10Cert3644_real_primal_bound (x : Fin lpqOrder10Cert3644.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3644 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3644 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3644 lpqOrder10Cert3644_valid x h

def lpqOrder10Cert3645 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10555,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 0, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3645_valid : lpqSparseCertificateCheck lpqOrder10Cert3645 = true := by
  decide +kernel

theorem lpqOrder10Cert3645_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3645 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3645_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3645.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3645 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3645 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3645 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3645 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3645 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3645 lpqOrder10Cert3645_semantic_valid) s

theorem lpqOrder10Cert3645_real_primal_bound (x : Fin lpqOrder10Cert3645.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3645 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3645 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3645 lpqOrder10Cert3645_valid x h

def lpqOrder10Cert3646 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10556,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 6, 7, 0, 1, 0, 0, 1, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 2, 7, 6, 6, 3, 9, 0, 3, 1, 1, 3, 7, 7, 7, 9, 4, 0, 1, 4, 4, 4, 5, 7, 7, 6, 7, 5, 1, 0, 0, 1, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 6, 7, 0, 1, 7, 0, 1, 8, 8, 8, 6, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3646_valid : lpqSparseCertificateCheck lpqOrder10Cert3646 = true := by
  decide +kernel

theorem lpqOrder10Cert3646_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3646 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3646_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3646.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3646 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3646 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3646 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3646 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3646 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3646 lpqOrder10Cert3646_semantic_valid) s

theorem lpqOrder10Cert3646_real_primal_bound (x : Fin lpqOrder10Cert3646.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3646 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3646 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3646 lpqOrder10Cert3646_valid x h

def lpqOrder10Cert3647 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10557,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 2, 5, 1, 7, 7, 8, 1, 0, 1, 1, 2, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 2, 6, 5, 6, 6, 8, 0, 6, 0, 0, 2, 7, 7, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3647_valid : lpqSparseCertificateCheck lpqOrder10Cert3647 = true := by
  decide +kernel

theorem lpqOrder10Cert3647_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3647 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3647_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3647.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3647 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3647 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3647 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3647 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3647 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3647 lpqOrder10Cert3647_semantic_valid) s

theorem lpqOrder10Cert3647_real_primal_bound (x : Fin lpqOrder10Cert3647.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3647 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3647 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3647 lpqOrder10Cert3647_valid x h

end Erdos23
