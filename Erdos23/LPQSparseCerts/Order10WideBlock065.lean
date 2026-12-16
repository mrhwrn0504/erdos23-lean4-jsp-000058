module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3120 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9269,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 7, 7, 7, 8, 1, 0, 0, 0, 7, 6, 2, 7, 7, 8, 0, 2, 2, 2, 7, 6, 7, 3, 7, 8, 0, 3, 3, 0, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 8, 6, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3120_valid : lpqSparseCertificateCheck lpqOrder10Cert3120 = true := by
  decide +kernel

theorem lpqOrder10Cert3120_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3120 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3120_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3120.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3120 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3120 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3120 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3120 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3120 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3120 lpqOrder10Cert3120_semantic_valid) s

theorem lpqOrder10Cert3120_real_primal_bound (x : Fin lpqOrder10Cert3120.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3120 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3120 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3120 lpqOrder10Cert3120_valid x h

def lpqOrder10Cert3121 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9270,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 7, 0, 1, 1, 1, 2, 9, 6, 2, 6, 7, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 8, 9, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 7, 0, 6, 1, 1, 2, 8, 7, 7, 6, 7, 0, 1, 7, 1, 2, 8, 8, 9, 8, 8, 0, 1, 1, 8, 0, 9, 8, 9, 9, 9, 0, 2, 2, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3121_valid : lpqSparseCertificateCheck lpqOrder10Cert3121 = true := by
  decide +kernel

theorem lpqOrder10Cert3121_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3121 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3121_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3121.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3121 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3121 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3121 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3121 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3121 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3121 lpqOrder10Cert3121_semantic_valid) s

theorem lpqOrder10Cert3121_real_primal_bound (x : Fin lpqOrder10Cert3121.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3121 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3121 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3121 lpqOrder10Cert3121_valid x h

def lpqOrder10Cert3122 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9271,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 9, 6, 2, 6, 7, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 8, 9, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 9, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3122_valid : lpqSparseCertificateCheck lpqOrder10Cert3122 = true := by
  decide +kernel

theorem lpqOrder10Cert3122_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3122 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3122_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3122.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3122 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3122 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3122 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3122 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3122 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3122 lpqOrder10Cert3122_semantic_valid) s

theorem lpqOrder10Cert3122_real_primal_bound (x : Fin lpqOrder10Cert3122.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3122 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3122 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3122 lpqOrder10Cert3122_valid x h

def lpqOrder10Cert3123 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9275,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 6, 7, 0, 1, 1, 1, 1, 9, 6, 2, 6, 7, 0, 2, 2, 2, 2, 9, 6, 6, 3, 8, 0, 3, 1, 3, 3, 9, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 6, 7, 0, 6, 1, 1, 1, 9, 7, 7, 6, 7, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3123_valid : lpqSparseCertificateCheck lpqOrder10Cert3123 = true := by
  decide +kernel

theorem lpqOrder10Cert3123_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3123 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3123_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3123.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3123 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3123 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3123 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3123 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3123 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3123 lpqOrder10Cert3123_semantic_valid) s

theorem lpqOrder10Cert3123_real_primal_bound (x : Fin lpqOrder10Cert3123.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3123 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3123 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3123 lpqOrder10Cert3123_valid x h

def lpqOrder10Cert3124 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9276,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3124_valid : lpqSparseCertificateCheck lpqOrder10Cert3124 = true := by
  decide +kernel

theorem lpqOrder10Cert3124_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3124 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3124_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3124.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3124 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3124 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3124 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3124 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3124 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3124 lpqOrder10Cert3124_semantic_valid) s

theorem lpqOrder10Cert3124_real_primal_bound (x : Fin lpqOrder10Cert3124.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3124 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3124 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3124 lpqOrder10Cert3124_valid x h

def lpqOrder10Cert3125 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9278,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 1, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 6, 9, 0, 1, 1, 1, 1, 7, 6, 2, 6, 9, 0, 2, 2, 2, 2, 7, 6, 6, 3, 9, 0, 3, 3, 3, 1, 9, 9, 9, 7, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 6, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3125_valid : lpqSparseCertificateCheck lpqOrder10Cert3125 = true := by
  decide +kernel

theorem lpqOrder10Cert3125_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3125 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3125_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3125.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3125 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3125 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3125 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3125 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3125 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3125 lpqOrder10Cert3125_semantic_valid) s

theorem lpqOrder10Cert3125_real_primal_bound (x : Fin lpqOrder10Cert3125.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3125 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3125 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3125 lpqOrder10Cert3125_valid x h

def lpqOrder10Cert3126 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9279,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 2, 7, 6, 6, 3, 8, 0, 3, 3, 3, 1, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3126_valid : lpqSparseCertificateCheck lpqOrder10Cert3126 = true := by
  decide +kernel

theorem lpqOrder10Cert3126_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3126 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3126_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3126.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3126 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3126 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3126 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3126 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3126 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3126 lpqOrder10Cert3126_semantic_valid) s

theorem lpqOrder10Cert3126_real_primal_bound (x : Fin lpqOrder10Cert3126.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3126 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3126 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3126 lpqOrder10Cert3126_valid x h

def lpqOrder10Cert3127 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9281,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 2, 9, 6, 6, 3, 9, 0, 3, 1, 1, 3, 7, 7, 7, 9, 4, 0, 1, 4, 4, 4, 5, 7, 7, 9, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 9, 7, 0, 1, 7, 0, 0, 8, 8, 8, 9, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3127_valid : lpqSparseCertificateCheck lpqOrder10Cert3127 = true := by
  decide +kernel

theorem lpqOrder10Cert3127_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3127 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3127_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3127.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3127 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3127 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3127 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3127 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3127 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3127 lpqOrder10Cert3127_semantic_valid) s

theorem lpqOrder10Cert3127_real_primal_bound (x : Fin lpqOrder10Cert3127.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3127 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3127 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3127 lpqOrder10Cert3127_valid x h

def lpqOrder10Cert3128 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9283,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 7, 7, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 8, 7, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3128_valid : lpqSparseCertificateCheck lpqOrder10Cert3128 = true := by
  decide +kernel

theorem lpqOrder10Cert3128_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3128 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3128_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3128.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3128 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3128 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3128 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3128 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3128 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3128 lpqOrder10Cert3128_semantic_valid) s

theorem lpqOrder10Cert3128_real_primal_bound (x : Fin lpqOrder10Cert3128.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3128 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3128 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3128 lpqOrder10Cert3128_valid x h

def lpqOrder10Cert3129 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9286,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 7, 7, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 8, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3129_valid : lpqSparseCertificateCheck lpqOrder10Cert3129 = true := by
  decide +kernel

theorem lpqOrder10Cert3129_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3129 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3129_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3129.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3129 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3129 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3129 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3129 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3129 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3129 lpqOrder10Cert3129_semantic_valid) s

theorem lpqOrder10Cert3129_real_primal_bound (x : Fin lpqOrder10Cert3129.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3129 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3129 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3129 lpqOrder10Cert3129_valid x h

def lpqOrder10Cert3130 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9293,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 1, 7, 1, 6, 6, 9, 0, 1, 1, 1, 1, 7, 6, 2, 6, 9, 0, 2, 2, 2, 2, 7, 6, 6, 3, 9, 0, 3, 3, 3, 3, 7, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 1, 7, 6, 6, 6, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3130_valid : lpqSparseCertificateCheck lpqOrder10Cert3130 = true := by
  decide +kernel

theorem lpqOrder10Cert3130_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3130 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3130_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3130.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3130 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3130 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3130 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3130 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3130 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3130 lpqOrder10Cert3130_semantic_valid) s

theorem lpqOrder10Cert3130_real_primal_bound (x : Fin lpqOrder10Cert3130.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3130 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3130 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3130 lpqOrder10Cert3130_valid x h

def lpqOrder10Cert3131 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9294,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 2, 7, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3131_valid : lpqSparseCertificateCheck lpqOrder10Cert3131 = true := by
  decide +kernel

theorem lpqOrder10Cert3131_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3131 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3131_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3131.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3131 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3131 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3131 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3131 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3131 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3131 lpqOrder10Cert3131_semantic_valid) s

theorem lpqOrder10Cert3131_real_primal_bound (x : Fin lpqOrder10Cert3131.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3131 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3131 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3131 lpqOrder10Cert3131_valid x h

def lpqOrder10Cert3132 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9297,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 0, 1, 0, 0, 1, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 7, 7, 8, 7, 5, 1, 0, 0, 1, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 8, 7, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3132_valid : lpqSparseCertificateCheck lpqOrder10Cert3132 = true := by
  decide +kernel

theorem lpqOrder10Cert3132_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3132 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3132_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3132.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3132 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3132 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3132 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3132 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3132 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3132 lpqOrder10Cert3132_semantic_valid) s

theorem lpqOrder10Cert3132_real_primal_bound (x : Fin lpqOrder10Cert3132.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3132 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3132 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3132 lpqOrder10Cert3132_valid x h

def lpqOrder10Cert3133 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9299,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 0, 1, 1, 0, 1, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 7, 0, 3, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 7, 5, 1, 1, 0, 1, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 7, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3133_valid : lpqSparseCertificateCheck lpqOrder10Cert3133 = true := by
  decide +kernel

theorem lpqOrder10Cert3133_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3133 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3133_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3133.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3133 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3133 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3133 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3133 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3133 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3133 lpqOrder10Cert3133_semantic_valid) s

theorem lpqOrder10Cert3133_real_primal_bound (x : Fin lpqOrder10Cert3133.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3133 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3133 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3133 lpqOrder10Cert3133_valid x h

def lpqOrder10Cert3134 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9301,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 6, 7, 0, 1, 1, 1, 1, 9, 6, 2, 6, 7, 0, 2, 2, 2, 2, 9, 6, 6, 3, 7, 0, 3, 3, 3, 3, 9, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 6, 7, 0, 6, 1, 1, 1, 9, 7, 7, 7, 7, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3134_valid : lpqSparseCertificateCheck lpqOrder10Cert3134 = true := by
  decide +kernel

theorem lpqOrder10Cert3134_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3134 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3134_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3134.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3134 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3134 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3134 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3134 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3134 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3134 lpqOrder10Cert3134_semantic_valid) s

theorem lpqOrder10Cert3134_real_primal_bound (x : Fin lpqOrder10Cert3134.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3134 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3134 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3134 lpqOrder10Cert3134_valid x h

def lpqOrder10Cert3135 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9302,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 7, 0, 3, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3135_valid : lpqSparseCertificateCheck lpqOrder10Cert3135 = true := by
  decide +kernel

theorem lpqOrder10Cert3135_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3135 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3135_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3135.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3135 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3135 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3135 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3135 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3135 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3135 lpqOrder10Cert3135_semantic_valid) s

theorem lpqOrder10Cert3135_real_primal_bound (x : Fin lpqOrder10Cert3135.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3135 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3135 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3135 lpqOrder10Cert3135_valid x h

def lpqOrder10Cert3136 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9304,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 2, 7, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 7, 7, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3136_valid : lpqSparseCertificateCheck lpqOrder10Cert3136 = true := by
  decide +kernel

theorem lpqOrder10Cert3136_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3136 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3136_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3136.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3136 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3136 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3136 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3136 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3136 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3136 lpqOrder10Cert3136_semantic_valid) s

theorem lpqOrder10Cert3136_real_primal_bound (x : Fin lpqOrder10Cert3136.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3136 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3136 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3136 lpqOrder10Cert3136_valid x h

def lpqOrder10Cert3137 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9306,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 0, 0, 0, 0, 0, 6, 1, 6, 6, 8, 0, 1, 1, 1, 1, 6, 6, 2, 6, 8, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 0, 5, 6, 6, 6, 8, 5, 0, 0, 0, 0, 6, 6, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 8, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3137_valid : lpqSparseCertificateCheck lpqOrder10Cert3137 = true := by
  decide +kernel

theorem lpqOrder10Cert3137_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3137 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3137_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3137.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3137 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3137 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3137 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3137 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3137 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3137 lpqOrder10Cert3137_semantic_valid) s

theorem lpqOrder10Cert3137_real_primal_bound (x : Fin lpqOrder10Cert3137.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3137 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3137 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3137 lpqOrder10Cert3137_valid x h

def lpqOrder10Cert3138 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9308,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 0, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 1, 7, 7, 2, 7, 7, 0, 0, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3138_valid : lpqSparseCertificateCheck lpqOrder10Cert3138 = true := by
  decide +kernel

theorem lpqOrder10Cert3138_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3138 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3138_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3138.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3138 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3138 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3138 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3138 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3138 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3138 lpqOrder10Cert3138_semantic_valid) s

theorem lpqOrder10Cert3138_real_primal_bound (x : Fin lpqOrder10Cert3138.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3138 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3138 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3138 lpqOrder10Cert3138_valid x h

def lpqOrder10Cert3139 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9317,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 0, 0, 0, 0, 0, 6, 1, 6, 6, 7, 0, 1, 1, 1, 1, 6, 6, 2, 6, 7, 0, 2, 2, 2, 0, 6, 6, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 6, 6, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3139_valid : lpqSparseCertificateCheck lpqOrder10Cert3139 = true := by
  decide +kernel

theorem lpqOrder10Cert3139_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3139 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3139_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3139.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3139 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3139 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3139 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3139 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3139 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3139 lpqOrder10Cert3139_semantic_valid) s

theorem lpqOrder10Cert3139_real_primal_bound (x : Fin lpqOrder10Cert3139.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3139 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3139 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3139 lpqOrder10Cert3139_valid x h

def lpqOrder10Cert3140 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9333,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 5, 1, 3, 3, 3, 1, 3, 3, 3, 5, 0, 4, 2, 2, 2, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 6, 0, 1, 0, 0, 0, 7, 1, 6, 6, 6, 0, 1, 1, 1, 1, 7, 6, 2, 6, 6, 0, 2, 2, 2, 2, 7, 6, 6, 3, 6, 0, 3, 3, 3, 3, 7, 6, 6, 6, 4, 0, 4, 1, 1, 1, 5, 7, 7, 7, 6, 5, 1, 0, 0, 0, 7, 6, 6, 6, 6, 0, 6, 1, 1, 1, 7, 7, 7, 7, 6, 0, 1, 7, 0, 0, 8, 8, 8, 8, 6, 0, 1, 0, 8, 0, 9, 9, 9, 9, 6, 0, 1, 0, 0, 9],
  demands := [(0, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3140_valid : lpqSparseCertificateCheck lpqOrder10Cert3140 = true := by
  decide +kernel

theorem lpqOrder10Cert3140_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3140 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3140_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3140.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3140 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3140 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3140 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3140 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3140 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3140 lpqOrder10Cert3140_semantic_valid) s

theorem lpqOrder10Cert3140_real_primal_bound (x : Fin lpqOrder10Cert3140.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3140 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3140 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3140 lpqOrder10Cert3140_valid x h

def lpqOrder10Cert3141 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9334,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 8, 0, 0, 0, 0, 1, 6, 1, 6, 6, 8, 0, 1, 1, 1, 1, 6, 6, 2, 6, 8, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 6, 8, 5, 0, 0, 0, 1, 6, 6, 6, 6, 8, 0, 6, 0, 0, 1, 7, 7, 7, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3141_valid : lpqSparseCertificateCheck lpqOrder10Cert3141 = true := by
  decide +kernel

theorem lpqOrder10Cert3141_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3141 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3141_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3141.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3141 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3141 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3141 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3141 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3141 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3141 lpqOrder10Cert3141_semantic_valid) s

theorem lpqOrder10Cert3141_real_primal_bound (x : Fin lpqOrder10Cert3141.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3141 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3141 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3141 lpqOrder10Cert3141_valid x h

def lpqOrder10Cert3142 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9336,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 0, 0, 0, 0, 1, 6, 1, 6, 6, 7, 0, 1, 1, 1, 1, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 6, 6, 6, 7, 5, 0, 0, 0, 1, 6, 6, 6, 6, 7, 0, 6, 0, 0, 1, 7, 7, 7, 6, 7, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3142_valid : lpqSparseCertificateCheck lpqOrder10Cert3142 = true := by
  decide +kernel

theorem lpqOrder10Cert3142_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3142 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3142_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3142.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3142 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3142 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3142 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3142 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3142 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3142 lpqOrder10Cert3142_semantic_valid) s

theorem lpqOrder10Cert3142_real_primal_bound (x : Fin lpqOrder10Cert3142.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3142 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3142 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3142 lpqOrder10Cert3142_valid x h

def lpqOrder10Cert3143 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9338,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 0, 0, 0, 0, 1, 6, 1, 6, 6, 7, 0, 1, 1, 1, 1, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 6, 7, 5, 0, 0, 0, 1, 6, 6, 6, 6, 7, 0, 6, 0, 0, 1, 7, 7, 7, 7, 7, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3143_valid : lpqSparseCertificateCheck lpqOrder10Cert3143 = true := by
  decide +kernel

theorem lpqOrder10Cert3143_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3143 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3143_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3143.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3143 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3143 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3143 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3143 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3143 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3143 lpqOrder10Cert3143_semantic_valid) s

theorem lpqOrder10Cert3143_real_primal_bound (x : Fin lpqOrder10Cert3143.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3143 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3143 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3143 lpqOrder10Cert3143_valid x h

def lpqOrder10Cert3144 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9343,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 6, 0, 1, 1, 1, 1, 7, 6, 2, 6, 6, 0, 2, 2, 2, 2, 7, 6, 6, 3, 6, 0, 3, 3, 3, 3, 8, 6, 6, 6, 4, 0, 4, 1, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 6, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3144_valid : lpqSparseCertificateCheck lpqOrder10Cert3144 = true := by
  decide +kernel

theorem lpqOrder10Cert3144_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3144 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3144_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3144.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3144 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3144 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3144 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3144 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3144 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3144 lpqOrder10Cert3144_semantic_valid) s

theorem lpqOrder10Cert3144_real_primal_bound (x : Fin lpqOrder10Cert3144.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3144 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3144 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3144 lpqOrder10Cert3144_valid x h

def lpqOrder10Cert3145 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9346,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 6, 6, 0, 1, 1, 1, 1, 9, 6, 2, 6, 6, 0, 2, 2, 2, 2, 9, 6, 6, 3, 6, 0, 3, 3, 3, 3, 9, 6, 6, 6, 4, 0, 4, 4, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 6, 6, 0, 6, 1, 1, 1, 9, 7, 7, 7, 7, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3145_valid : lpqSparseCertificateCheck lpqOrder10Cert3145 = true := by
  decide +kernel

theorem lpqOrder10Cert3145_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3145 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3145_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3145.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3145 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3145 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3145 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3145 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3145 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3145 lpqOrder10Cert3145_semantic_valid) s

theorem lpqOrder10Cert3145_real_primal_bound (x : Fin lpqOrder10Cert3145.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3145 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3145 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3145 lpqOrder10Cert3145_valid x h

def lpqOrder10Cert3146 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9347,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 6, 0, 1, 1, 1, 1, 8, 6, 2, 6, 6, 0, 2, 2, 2, 2, 8, 6, 6, 3, 6, 0, 3, 3, 3, 3, 8, 6, 6, 6, 4, 0, 4, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 6, 0, 6, 1, 1, 1, 8, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3146_valid : lpqSparseCertificateCheck lpqOrder10Cert3146 = true := by
  decide +kernel

theorem lpqOrder10Cert3146_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3146 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3146_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3146.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3146 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3146 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3146 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3146 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3146 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3146 lpqOrder10Cert3146_semantic_valid) s

theorem lpqOrder10Cert3146_real_primal_bound (x : Fin lpqOrder10Cert3146.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3146 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3146 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3146 lpqOrder10Cert3146_valid x h

def lpqOrder10Cert3147 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9349,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 6, 0, 1, 1, 1, 1, 7, 6, 2, 6, 6, 0, 2, 2, 2, 2, 7, 6, 6, 3, 6, 0, 3, 3, 3, 3, 7, 6, 6, 6, 4, 0, 4, 4, 4, 4, 5, 7, 7, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 6, 0, 6, 1, 1, 1, 7, 7, 7, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3147_valid : lpqSparseCertificateCheck lpqOrder10Cert3147 = true := by
  decide +kernel

theorem lpqOrder10Cert3147_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3147 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3147_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3147.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3147 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3147 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3147 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3147 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3147 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3147 lpqOrder10Cert3147_semantic_valid) s

theorem lpqOrder10Cert3147_real_primal_bound (x : Fin lpqOrder10Cert3147.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3147 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3147 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3147 lpqOrder10Cert3147_valid x h

def lpqOrder10Cert3148 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9356,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 5, 1, 3, 2, 2, 0, 4, 4, 3, 1, 5, 1, 3, 2, 4, 4, 0, 2, 3, 5, 1, 3, 1, 2, 4, 4, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 5, 5, 4, 0, 6, 2, 4, 3, 5, 5, 1, 1, 4, 6, 0, 4, 2, 1, 1, 1, 3, 3, 2, 2, 4, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 0, 1, 3, 0, 0, 8, 1, 6, 9, 9, 0, 1, 3, 1, 0, 8, 6, 2, 9, 9, 0, 2, 3, 2, 0, 9, 8, 8, 3, 7, 0, 1, 3, 0, 3, 9, 8, 8, 7, 4, 0, 1, 4, 0, 4, 5, 8, 8, 9, 9, 5, 1, 3, 0, 0, 8, 6, 6, 9, 9, 0, 6, 3, 1, 0, 9, 8, 8, 7, 7, 0, 1, 7, 0, 3, 8, 8, 8, 9, 9, 0, 1, 3, 8, 0, 9, 8, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (163, ((49 : ℚ) / (2 : ℚ))), (332, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3148_valid : lpqSparseCertificateCheck lpqOrder10Cert3148 = true := by
  decide +kernel

theorem lpqOrder10Cert3148_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3148 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3148_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3148.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3148 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3148 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3148 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3148 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3148 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3148 lpqOrder10Cert3148_semantic_valid) s

theorem lpqOrder10Cert3148_real_primal_bound (x : Fin lpqOrder10Cert3148.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3148 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3148 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3148 lpqOrder10Cert3148_valid x h

def lpqOrder10Cert3149 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9357,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 1, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 5, 3, 2, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 7, 9, 0, 0, 2, 2, 0, 5, 1, 9, 7, 9, 1, 1, 2, 2, 1, 9, 9, 2, 7, 9, 0, 0, 2, 2, 2, 9, 9, 7, 3, 9, 0, 0, 3, 3, 2, 9, 9, 9, 7, 4, 0, 0, 2, 2, 4, 5, 5, 9, 7, 9, 5, 0, 2, 2, 0, 6, 6, 9, 7, 9, 0, 6, 2, 2, 0, 9, 9, 7, 7, 9, 0, 0, 7, 2, 2, 9, 9, 8, 8, 9, 0, 0, 2, 8, 2, 9, 9, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3149_valid : lpqSparseCertificateCheck lpqOrder10Cert3149 = true := by
  decide +kernel

theorem lpqOrder10Cert3149_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3149 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3149_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3149.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3149 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3149 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3149 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3149 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3149 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3149 lpqOrder10Cert3149_semantic_valid) s

theorem lpqOrder10Cert3149_real_primal_bound (x : Fin lpqOrder10Cert3149.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3149 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3149 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3149 lpqOrder10Cert3149_valid x h

def lpqOrder10Cert3150 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9358,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 9, 9, 0, 0, 2, 2, 0, 5, 1, 9, 9, 9, 1, 1, 2, 2, 1, 9, 9, 2, 7, 9, 0, 0, 2, 2, 2, 9, 9, 7, 3, 9, 0, 0, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 2, 2, 4, 5, 5, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 9, 7, 7, 9, 0, 0, 7, 2, 2, 9, 9, 8, 8, 9, 0, 0, 2, 8, 2, 9, 9, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3150_valid : lpqSparseCertificateCheck lpqOrder10Cert3150 = true := by
  decide +kernel

theorem lpqOrder10Cert3150_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3150 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3150_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3150.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3150 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3150 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3150 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3150 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3150 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3150 lpqOrder10Cert3150_semantic_valid) s

theorem lpqOrder10Cert3150_real_primal_bound (x : Fin lpqOrder10Cert3150.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3150 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3150 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3150 lpqOrder10Cert3150_valid x h

def lpqOrder10Cert3151 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9360,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 9, 0, 0, 2, 0, 1, 5, 1, 9, 9, 9, 1, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 0, 2, 2, 2, 8, 9, 7, 3, 9, 0, 0, 3, 3, 3, 5, 9, 9, 9, 4, 1, 1, 2, 2, 4, 5, 5, 8, 8, 9, 5, 0, 2, 0, 1, 6, 6, 8, 8, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 9, 0, 0, 7, 2, 2, 8, 5, 8, 8, 9, 0, 0, 2, 8, 2, 5, 9, 9, 9, 9, 1, 1, 2, 2, 9],
  demands := [(0, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3151_valid : lpqSparseCertificateCheck lpqOrder10Cert3151 = true := by
  decide +kernel

theorem lpqOrder10Cert3151_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3151 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3151_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3151.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3151 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3151 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3151 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3151 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3151 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3151 lpqOrder10Cert3151_semantic_valid) s

theorem lpqOrder10Cert3151_real_primal_bound (x : Fin lpqOrder10Cert3151.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3151 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3151 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3151 lpqOrder10Cert3151_valid x h

def lpqOrder10Cert3152 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9361,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 8, 7, 0, 1, 0, 1, 0, 6, 6, 2, 8, 7, 0, 2, 0, 2, 0, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 6, 6, 7, 4, 0, 0, 4, 0, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 6, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 7, 0, 0, 0, 8, 0, 9, 6, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [(1, 4), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3152_valid : lpqSparseCertificateCheck lpqOrder10Cert3152 = true := by
  decide +kernel

theorem lpqOrder10Cert3152_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3152 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3152_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3152.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3152 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3152 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3152 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3152 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3152 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3152 lpqOrder10Cert3152_semantic_valid) s

theorem lpqOrder10Cert3152_real_primal_bound (x : Fin lpqOrder10Cert3152.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3152 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3152 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3152 lpqOrder10Cert3152_valid x h

def lpqOrder10Cert3153 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9368,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 9, 0, 0, 2, 0, 0, 5, 1, 8, 8, 9, 1, 1, 2, 1, 1, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 2, 0, 4, 5, 5, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3153_valid : lpqSparseCertificateCheck lpqOrder10Cert3153 = true := by
  decide +kernel

theorem lpqOrder10Cert3153_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3153 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3153_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3153.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3153 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3153 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3153 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3153 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3153 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3153 lpqOrder10Cert3153_semantic_valid) s

theorem lpqOrder10Cert3153_real_primal_bound (x : Fin lpqOrder10Cert3153.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3153 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3153 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3153 lpqOrder10Cert3153_valid x h

def lpqOrder10Cert3154 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9371,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 3, 1, 3, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 1, 1, 3, 3, 5, 5, 0, 4, 4, 2, 4, 3, 1, 3, 5, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 2, 0, 2, 8, 1, 8, 7, 7, 0, 1, 2, 1, 2, 8, 8, 2, 7, 7, 0, 1, 2, 2, 2, 8, 8, 7, 3, 7, 0, 1, 3, 2, 3, 8, 8, 7, 7, 4, 0, 1, 4, 2, 4, 5, 8, 8, 7, 7, 5, 1, 2, 0, 2, 8, 6, 8, 7, 7, 0, 6, 2, 1, 2, 8, 8, 7, 7, 7, 0, 1, 7, 2, 2, 8, 8, 8, 7, 7, 0, 1, 2, 8, 2, 8, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3154_valid : lpqSparseCertificateCheck lpqOrder10Cert3154 = true := by
  decide +kernel

theorem lpqOrder10Cert3154_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3154 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3154_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3154.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3154 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3154 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3154 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3154 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3154 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3154 lpqOrder10Cert3154_semantic_valid) s

theorem lpqOrder10Cert3154_real_primal_bound (x : Fin lpqOrder10Cert3154.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3154 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3154 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3154 lpqOrder10Cert3154_valid x h

def lpqOrder10Cert3155 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9372,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 6, 1, 1, 3, 5, 5, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 7, 5, 3, 1, 1, 6, 4, 2, 2, 0, 7, 5, 3, 1, 1, 1, 3, 5, 7, 7, 0, 2, 4, 6, 6, 1, 1, 3, 5, 5, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 5, 3, 1, 1, 1, 6, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 2, 2, 6, 1, 7, 8, 8, 0, 1, 1, 2, 2, 6, 7, 2, 8, 8, 0, 1, 2, 2, 2, 6, 7, 8, 3, 8, 0, 1, 2, 3, 3, 6, 7, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 2, 2, 6, 6, 7, 8, 8, 0, 6, 1, 2, 2, 6, 7, 7, 8, 8, 0, 1, 7, 2, 2, 6, 7, 8, 8, 8, 0, 1, 2, 8, 2, 6, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  weights := [25, 49, 49, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3155_valid : lpqSparseCertificateCheck lpqOrder10Cert3155 = true := by
  decide +kernel

theorem lpqOrder10Cert3155_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3155 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3155_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3155.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3155 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3155 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3155 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3155 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3155 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3155 lpqOrder10Cert3155_semantic_valid) s

theorem lpqOrder10Cert3155_real_primal_bound (x : Fin lpqOrder10Cert3155.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3155 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3155 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3155 lpqOrder10Cert3155_valid x h

def lpqOrder10Cert3156 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9373,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 5, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 4, 4, 3, 1, 5, 1, 3, 4, 2, 4, 0, 2, 5, 3, 1, 3, 1, 4, 2, 4, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 5, 5, 0, 4, 6, 2, 4, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 5, 3, 5, 1, 1, 6, 4, 0, 4, 2, 1, 1, 1, 3, 3, 2, 2, 4, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 0, 1, 3, 0, 1, 8, 1, 6, 9, 9, 0, 1, 3, 1, 1, 8, 6, 2, 9, 9, 0, 2, 3, 2, 1, 8, 9, 6, 3, 7, 0, 1, 3, 1, 3, 8, 9, 6, 7, 4, 0, 1, 4, 1, 4, 5, 8, 8, 9, 9, 5, 1, 3, 0, 1, 8, 6, 6, 9, 9, 0, 6, 3, 1, 1, 8, 9, 6, 7, 7, 0, 1, 7, 1, 3, 8, 8, 8, 9, 9, 0, 1, 3, 8, 1, 8, 9, 6, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 3), (0, 4), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3156_valid : lpqSparseCertificateCheck lpqOrder10Cert3156 = true := by
  decide +kernel

theorem lpqOrder10Cert3156_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3156 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3156_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3156.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3156 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3156 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3156 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3156 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3156 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3156 lpqOrder10Cert3156_semantic_valid) s

theorem lpqOrder10Cert3156_real_primal_bound (x : Fin lpqOrder10Cert3156.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3156 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3156 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3156 lpqOrder10Cert3156_valid x h

def lpqOrder10Cert3157 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9374,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 4, 2, 4, 0, 5, 5, 3, 3, 1, 1, 1, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 8, 8, 9, 0, 0, 2, 0, 2, 5, 1, 8, 8, 9, 1, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 2, 8, 8, 9, 7, 4, 0, 0, 2, 2, 4, 5, 5, 8, 8, 9, 5, 0, 2, 0, 2, 6, 6, 8, 8, 9, 0, 6, 2, 0, 2, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 2, 8, 8, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (3, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(330, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3157_valid : lpqSparseCertificateCheck lpqOrder10Cert3157 = true := by
  decide +kernel

theorem lpqOrder10Cert3157_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3157 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3157_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3157.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3157 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3157 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3157 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3157 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3157 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3157 lpqOrder10Cert3157_semantic_valid) s

theorem lpqOrder10Cert3157_real_primal_bound (x : Fin lpqOrder10Cert3157.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3157 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3157 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3157 lpqOrder10Cert3157_valid x h

def lpqOrder10Cert3158 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9376,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 4, 1, 3, 5, 1, 3, 2, 2, 0, 4, 4, 3, 1, 5, 1, 3, 2, 4, 4, 0, 2, 3, 3, 1, 5, 1, 2, 4, 4, 2, 0, 3, 3, 1, 5, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 5, 5, 1, 1, 4, 4, 0, 6, 2, 3, 1, 1, 5, 5, 2, 2, 6, 0, 4, 1, 3, 3, 1, 1, 2, 2, 2, 4, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 3, 1, 0, 5, 1, 8, 9, 9, 1, 0, 3, 1, 0, 6, 8, 2, 9, 9, 0, 2, 3, 2, 0, 9, 5, 6, 3, 7, 0, 0, 3, 1, 3, 9, 5, 6, 7, 4, 0, 0, 4, 1, 4, 5, 5, 6, 9, 9, 5, 0, 3, 1, 0, 6, 5, 6, 9, 9, 0, 6, 3, 2, 0, 9, 5, 6, 7, 7, 0, 0, 7, 1, 3, 5, 8, 8, 9, 9, 1, 2, 3, 8, 0, 9, 5, 6, 9, 9, 0, 0, 3, 1, 9],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4), (5, 7), (6, 7), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3158_valid : lpqSparseCertificateCheck lpqOrder10Cert3158 = true := by
  decide +kernel

theorem lpqOrder10Cert3158_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3158 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3158_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3158.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3158 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3158 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3158 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3158 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3158 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3158 lpqOrder10Cert3158_semantic_valid) s

theorem lpqOrder10Cert3158_real_primal_bound (x : Fin lpqOrder10Cert3158.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3158 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3158 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3158 lpqOrder10Cert3158_valid x h

def lpqOrder10Cert3159 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9377,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 4, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 5, 3, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 8, 7, 8, 0, 0, 2, 0, 4, 5, 1, 8, 7, 8, 1, 1, 2, 1, 4, 8, 8, 2, 7, 8, 0, 0, 2, 2, 3, 8, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 5, 8, 7, 8, 5, 0, 2, 0, 4, 6, 6, 8, 7, 8, 0, 6, 2, 0, 4, 8, 8, 7, 7, 8, 0, 0, 7, 2, 3, 8, 8, 8, 7, 8, 0, 0, 2, 8, 4, 8, 8, 7, 9, 9, 0, 0, 3, 4, 9],
  demands := [(0, 3), (1, 3), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(324, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3159_valid : lpqSparseCertificateCheck lpqOrder10Cert3159 = true := by
  decide +kernel

theorem lpqOrder10Cert3159_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3159 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3159_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3159.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3159 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3159 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3159 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3159 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3159 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3159 lpqOrder10Cert3159_semantic_valid) s

theorem lpqOrder10Cert3159_real_primal_bound (x : Fin lpqOrder10Cert3159.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3159 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3159 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3159 lpqOrder10Cert3159_valid x h

def lpqOrder10Cert3160 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9379,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 4, 4, 4, 1, 1, 5, 3, 5, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 4, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 5, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 2, 5, 1, 8, 8, 8, 1, 1, 2, 0, 2, 8, 5, 2, 7, 8, 0, 0, 2, 2, 2, 8, 5, 7, 3, 8, 0, 0, 3, 3, 2, 8, 5, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 2, 6, 6, 8, 8, 8, 0, 6, 2, 0, 2, 8, 5, 7, 7, 8, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 8, 5, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3160_valid : lpqSparseCertificateCheck lpqOrder10Cert3160 = true := by
  decide +kernel

theorem lpqOrder10Cert3160_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3160 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3160_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3160.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3160 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3160 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3160 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3160 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3160 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3160 lpqOrder10Cert3160_semantic_valid) s

theorem lpqOrder10Cert3160_real_primal_bound (x : Fin lpqOrder10Cert3160.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3160 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3160 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3160 lpqOrder10Cert3160_valid x h

def lpqOrder10Cert3161 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9380,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 2, 5, 1, 8, 8, 8, 1, 1, 2, 1, 2, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 8, 0, 0, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 2, 6, 6, 8, 8, 8, 0, 6, 2, 0, 2, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 2, 8, 8, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3161_valid : lpqSparseCertificateCheck lpqOrder10Cert3161 = true := by
  decide +kernel

theorem lpqOrder10Cert3161_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3161 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3161_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3161.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3161 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3161 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3161 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3161 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3161 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3161 lpqOrder10Cert3161_semantic_valid) s

theorem lpqOrder10Cert3161_real_primal_bound (x : Fin lpqOrder10Cert3161.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3161 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3161 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3161 lpqOrder10Cert3161_valid x h

def lpqOrder10Cert3162 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9381,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 3, 1, 2, 0, 4, 6, 6, 4, 1, 5, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 4, 6, 2, 0, 2, 4, 5, 1, 1, 3, 4, 6, 2, 2, 0, 4, 5, 1, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 5, 3, 0, 4, 4, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 3, 5, 1, 1, 1, 3, 4, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 7, 9, 0, 2, 2, 0, 6, 1, 9, 7, 7, 9, 1, 2, 2, 0, 9, 6, 2, 7, 7, 9, 0, 2, 2, 2, 9, 6, 7, 3, 7, 9, 0, 3, 3, 2, 9, 6, 7, 7, 4, 9, 0, 4, 4, 2, 9, 6, 9, 7, 7, 5, 0, 2, 2, 5, 6, 6, 9, 7, 7, 9, 6, 2, 2, 0, 9, 6, 7, 7, 7, 9, 0, 7, 2, 2, 9, 6, 8, 8, 8, 9, 0, 2, 8, 2, 9, 6, 9, 7, 7, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (206, ((49 : ℚ) / (2 : ℚ))), (478, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3162_valid : lpqSparseCertificateCheck lpqOrder10Cert3162 = true := by
  decide +kernel

theorem lpqOrder10Cert3162_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3162 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3162_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3162.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3162 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3162 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3162 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3162 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3162 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3162 lpqOrder10Cert3162_semantic_valid) s

theorem lpqOrder10Cert3162_real_primal_bound (x : Fin lpqOrder10Cert3162.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3162 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3162 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3162 lpqOrder10Cert3162_valid x h

def lpqOrder10Cert3163 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9384,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 3, 1, 3, 2, 0, 2, 4, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 2, 5, 1, 3, 1, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 4, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 4, 2, 4, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 7, 9, 0, 2, 0, 2, 6, 1, 8, 7, 7, 9, 1, 2, 1, 2, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 2, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 2, 8, 8, 9, 9, 7, 5, 0, 2, 2, 5, 6, 6, 8, 7, 7, 9, 6, 2, 0, 2, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 7, 7, 9, 0, 2, 8, 2, 8, 8, 9, 9, 7, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3163_valid : lpqSparseCertificateCheck lpqOrder10Cert3163 = true := by
  decide +kernel

theorem lpqOrder10Cert3163_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3163 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3163_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3163.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3163 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3163 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3163 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3163 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3163 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3163 lpqOrder10Cert3163_semantic_valid) s

theorem lpqOrder10Cert3163_real_primal_bound (x : Fin lpqOrder10Cert3163.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3163 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3163 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3163 lpqOrder10Cert3163_valid x h

def lpqOrder10Cert3164 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9385,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 9), (7, 8), (8, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 1, 1, 2, 1, 2, 2, 0, 3, 3, 3, 1, 1, 2, 1, 2, 3, 3, 0, 2, 2, 4, 4, 1, 2, 1, 3, 3, 2, 0, 4, 4, 4, 1, 2, 3, 3, 3, 2, 4, 0, 4, 4, 3, 2, 1, 1, 1, 4, 4, 4, 0, 2, 3, 2, 3, 1, 1, 4, 4, 4, 2, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 3, 1, 3, 3, 2, 1, 0],
  parents := [0, 5, 7, 7, 9, 0, 0, 8, 0, 8, 5, 1, 7, 7, 9, 1, 1, 8, 1, 8, 8, 8, 2, 7, 9, 0, 0, 2, 7, 2, 8, 8, 7, 3, 9, 0, 0, 3, 7, 2, 8, 8, 9, 7, 4, 0, 0, 2, 9, 4, 5, 5, 7, 7, 9, 5, 0, 8, 0, 8, 6, 6, 7, 7, 9, 0, 6, 8, 0, 8, 8, 8, 7, 7, 9, 0, 0, 7, 7, 2, 8, 8, 7, 7, 9, 0, 0, 8, 8, 8, 8, 8, 9, 7, 9, 0, 0, 2, 9, 9],
  demands := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3164_valid : lpqSparseCertificateCheck lpqOrder10Cert3164 = true := by
  decide +kernel

theorem lpqOrder10Cert3164_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3164 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3164_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3164.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3164 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3164 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3164 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3164 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3164 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3164 lpqOrder10Cert3164_semantic_valid) s

theorem lpqOrder10Cert3164_real_primal_bound (x : Fin lpqOrder10Cert3164.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3164 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3164 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3164 lpqOrder10Cert3164_valid x h

def lpqOrder10Cert3165 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9386,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 4, 3, 1, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 1, 1, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 3), (2, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3165_valid : lpqSparseCertificateCheck lpqOrder10Cert3165 = true := by
  decide +kernel

theorem lpqOrder10Cert3165_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3165 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3165_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3165.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3165 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3165 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3165 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3165 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3165 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3165 lpqOrder10Cert3165_semantic_valid) s

theorem lpqOrder10Cert3165_real_primal_bound (x : Fin lpqOrder10Cert3165.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3165 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3165 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3165 lpqOrder10Cert3165_valid x h

def lpqOrder10Cert3166 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9387,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 1, 1, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 2, 2, 7, 8, 8, 3, 8, 0, 1, 1, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 1, 1, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 1, 1, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3166_valid : lpqSparseCertificateCheck lpqOrder10Cert3166 = true := by
  decide +kernel

theorem lpqOrder10Cert3166_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3166 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3166_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3166.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3166 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3166 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3166 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3166 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3166 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3166 lpqOrder10Cert3166_semantic_valid) s

theorem lpqOrder10Cert3166_real_primal_bound (x : Fin lpqOrder10Cert3166.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3166 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3166 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3166 lpqOrder10Cert3166_valid x h

def lpqOrder10Cert3167 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9388,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 9, 8, 0, 0, 2, 0, 0, 5, 1, 8, 9, 8, 1, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 0, 2, 2, 3, 9, 9, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 5, 8, 9, 8, 5, 0, 2, 0, 0, 6, 6, 8, 9, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 3, 8, 8, 8, 9, 8, 0, 0, 2, 8, 0, 9, 9, 8, 9, 9, 0, 0, 3, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3167_valid : lpqSparseCertificateCheck lpqOrder10Cert3167 = true := by
  decide +kernel

theorem lpqOrder10Cert3167_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3167 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3167_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3167.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3167 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3167 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3167 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3167 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3167 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3167 lpqOrder10Cert3167_semantic_valid) s

theorem lpqOrder10Cert3167_real_primal_bound (x : Fin lpqOrder10Cert3167.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3167 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3167 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3167 lpqOrder10Cert3167_valid x h

end Erdos23
