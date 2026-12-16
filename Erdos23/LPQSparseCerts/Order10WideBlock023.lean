module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1104 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3181,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 5, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 4, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 1, 6, 6, 7, 7, 2, 9, 9, 8, 0, 2, 6, 7, 6, 6, 7, 3, 8, 8, 8, 9, 3, 3, 6, 6, 7, 8, 4, 8, 8, 9, 4, 4, 6, 6, 7, 8, 8, 5, 8, 9, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 9, 9, 8, 0, 7, 6, 7, 6, 6, 7, 8, 8, 8, 8, 9, 8, 3, 6, 6, 7, 9, 9, 8, 9, 9, 3, 9],
  demands := [(2, 8), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1104_valid : lpqSparseCertificateCheck lpqOrder10Cert1104 = true := by
  decide +kernel

theorem lpqOrder10Cert1104_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1104 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1104_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1104.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1104 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1104 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1104 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1104 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1104 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1104 lpqOrder10Cert1104_semantic_valid) s

theorem lpqOrder10Cert1104_real_primal_bound (x : Fin lpqOrder10Cert1104.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1104 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1104 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1104 lpqOrder10Cert1104_valid x h

def lpqOrder10Cert1105 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3182,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 1, 6, 6, 7, 7, 2, 9, 9, 9, 0, 2, 6, 7, 6, 6, 7, 3, 8, 8, 8, 9, 3, 3, 6, 6, 7, 8, 4, 8, 8, 9, 4, 4, 6, 6, 7, 8, 8, 5, 8, 9, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 9, 9, 9, 0, 7, 6, 7, 6, 6, 7, 8, 8, 8, 8, 9, 8, 3, 6, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1105_valid : lpqSparseCertificateCheck lpqOrder10Cert1105 = true := by
  decide +kernel

theorem lpqOrder10Cert1105_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1105 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1105_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1105.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1105 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1105 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1105 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1105 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1105 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1105 lpqOrder10Cert1105_semantic_valid) s

theorem lpqOrder10Cert1105_real_primal_bound (x : Fin lpqOrder10Cert1105.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1105 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1105 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1105 lpqOrder10Cert1105_valid x h

def lpqOrder10Cert1106 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3199,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 2, 3, 1, 3, 1, 2, 2, 4, 0, 2, 6, 3, 3, 1, 5, 2, 2, 4, 2, 0, 6, 3, 3, 1, 5, 4, 4, 2, 6, 6, 0, 5, 3, 5, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 5, 2, 2, 0, 4, 3, 3, 1, 5, 5, 1, 4, 2, 4, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 1, 2, 7, 7, 2, 8, 8, 9, 0, 2, 0, 2, 8, 8, 7, 3, 8, 9, 0, 0, 3, 2, 8, 8, 7, 8, 4, 9, 0, 0, 4, 2, 7, 7, 9, 8, 8, 5, 0, 2, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 8, 8, 9, 0, 2, 0, 9],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 9), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(274, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1106_valid : lpqSparseCertificateCheck lpqOrder10Cert1106 = true := by
  decide +kernel

theorem lpqOrder10Cert1106_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1106 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1106_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1106.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1106 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1106 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1106 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1106 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1106 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1106 lpqOrder10Cert1106_semantic_valid) s

theorem lpqOrder10Cert1106_real_primal_bound (x : Fin lpqOrder10Cert1106.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1106 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1106 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1106 lpqOrder10Cert1106_valid x h

def lpqOrder10Cert1107 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3200,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 3, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 4, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 0, 2, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 2, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 7, 7, 9, 8, 8, 5, 0, 2, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 8, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1107_valid : lpqSparseCertificateCheck lpqOrder10Cert1107 = true := by
  decide +kernel

theorem lpqOrder10Cert1107_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1107 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1107_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1107.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1107 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1107 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1107 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1107 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1107 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1107 lpqOrder10Cert1107_semantic_valid) s

theorem lpqOrder10Cert1107_real_primal_bound (x : Fin lpqOrder10Cert1107.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1107 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1107 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1107 lpqOrder10Cert1107_valid x h

def lpqOrder10Cert1108 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3201,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 4, 4, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 3, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 1, 1, 2, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 2, 8, 8, 8, 8, 4, 9, 0, 0, 4, 2, 7, 7, 9, 8, 8, 5, 0, 2, 2, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 8, 8, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (3, 5), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1108_valid : lpqSparseCertificateCheck lpqOrder10Cert1108 = true := by
  decide +kernel

theorem lpqOrder10Cert1108_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1108 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1108_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1108.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1108 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1108 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1108 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1108 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1108 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1108 lpqOrder10Cert1108_semantic_valid) s

theorem lpqOrder10Cert1108_real_primal_bound (x : Fin lpqOrder10Cert1108.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1108 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1108 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1108 lpqOrder10Cert1108_valid x h

def lpqOrder10Cert1109 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3202,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 3, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 0, 2, 7, 7, 2, 9, 8, 8, 0, 2, 0, 2, 8, 6, 9, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 3, 8, 6, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 7, 7, 9, 9, 8, 8, 0, 2, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1109_valid : lpqSparseCertificateCheck lpqOrder10Cert1109 = true := by
  decide +kernel

theorem lpqOrder10Cert1109_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1109 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1109_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1109.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1109 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1109 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1109 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1109 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1109 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1109 lpqOrder10Cert1109_semantic_valid) s

theorem lpqOrder10Cert1109_real_primal_bound (x : Fin lpqOrder10Cert1109.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1109 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1109 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1109 lpqOrder10Cert1109_valid x h

def lpqOrder10Cert1110 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3203,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 1, 2, 7, 7, 2, 9, 8, 8, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 3, 8, 8, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 7, 7, 9, 9, 8, 8, 0, 2, 3, 9],
  demands := [(2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(262, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1110_valid : lpqSparseCertificateCheck lpqOrder10Cert1110 = true := by
  decide +kernel

theorem lpqOrder10Cert1110_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1110 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1110_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1110.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1110 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1110 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1110 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1110 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1110 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1110 lpqOrder10Cert1110_semantic_valid) s

theorem lpqOrder10Cert1110_real_primal_bound (x : Fin lpqOrder10Cert1110.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1110 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1110 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1110 lpqOrder10Cert1110_valid x h

def lpqOrder10Cert1111 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3204,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 2, 5, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 1, 3, 4, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 3, 3, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 2, 2, 6, 1, 7, 8, 8, 8, 1, 1, 2, 2, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 7, 7, 8, 3, 8, 8, 0, 2, 3, 3, 7, 7, 8, 8, 4, 8, 0, 2, 4, 2, 7, 7, 8, 8, 8, 5, 0, 2, 5, 2, 6, 6, 7, 8, 8, 8, 6, 0, 2, 2, 7, 7, 7, 8, 8, 8, 0, 7, 2, 2, 7, 7, 8, 8, 8, 8, 0, 2, 8, 2, 7, 7, 9, 9, 8, 8, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1111_valid : lpqSparseCertificateCheck lpqOrder10Cert1111 = true := by
  decide +kernel

theorem lpqOrder10Cert1111_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1111 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1111_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1111.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1111 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1111 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1111 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1111 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1111 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1111 lpqOrder10Cert1111_semantic_valid) s

theorem lpqOrder10Cert1111_real_primal_bound (x : Fin lpqOrder10Cert1111.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1111 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1111 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1111 lpqOrder10Cert1111_valid x h

def lpqOrder10Cert1112 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3205,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 3, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 0, 2, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 2, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 8, 8, 0, 2, 2, 9],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1112_valid : lpqSparseCertificateCheck lpqOrder10Cert1112 = true := by
  decide +kernel

theorem lpqOrder10Cert1112_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1112 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1112_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1112.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1112 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1112 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1112 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1112 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1112 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1112 lpqOrder10Cert1112_semantic_valid) s

theorem lpqOrder10Cert1112_real_primal_bound (x : Fin lpqOrder10Cert1112.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1112 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1112 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1112 lpqOrder10Cert1112_valid x h

def lpqOrder10Cert1113 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3206,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 1, 1, 2, 7, 7, 2, 8, 8, 8, 0, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 2, 8, 8, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 8, 8, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1113_valid : lpqSparseCertificateCheck lpqOrder10Cert1113 = true := by
  decide +kernel

theorem lpqOrder10Cert1113_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1113 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1113_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1113.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1113 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1113 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1113 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1113 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1113 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1113 lpqOrder10Cert1113_semantic_valid) s

theorem lpqOrder10Cert1113_real_primal_bound (x : Fin lpqOrder10Cert1113.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1113 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1113 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1113 lpqOrder10Cert1113_valid x h

def lpqOrder10Cert1114 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3210,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 5, 5, 2, 3, 1, 4, 1, 3, 3, 5, 0, 2, 7, 2, 4, 1, 6, 3, 3, 5, 2, 0, 7, 2, 4, 1, 6, 4, 4, 2, 7, 7, 0, 5, 3, 6, 1, 1, 1, 3, 2, 2, 5, 0, 2, 1, 4, 1, 1, 1, 4, 4, 3, 2, 0, 3, 2, 2, 2, 4, 1, 1, 6, 1, 3, 0, 5, 3, 3, 1, 6, 6, 1, 4, 2, 5, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 2, 6, 1, 7, 8, 8, 9, 1, 1, 6, 2, 7, 7, 2, 8, 8, 9, 0, 2, 6, 2, 6, 6, 7, 3, 8, 9, 8, 0, 3, 2, 6, 6, 7, 8, 4, 9, 8, 0, 4, 2, 7, 7, 9, 8, 8, 5, 0, 2, 6, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 2, 7, 7, 7, 8, 8, 9, 0, 7, 6, 2, 6, 6, 7, 8, 8, 9, 8, 0, 8, 2, 7, 7, 9, 8, 8, 9, 0, 2, 6, 9],
  demands := [(0, 5), (1, 5), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 49, 49, 25],
  dualCuts := [(140, ((24 : ℚ) / (1 : ℚ))), (272, ((24 : ℚ) / (1 : ℚ))), (338, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1114_valid : lpqSparseCertificateCheck lpqOrder10Cert1114 = true := by
  decide +kernel

theorem lpqOrder10Cert1114_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1114 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1114_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1114.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1114 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1114 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1114 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1114 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1114 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1114 lpqOrder10Cert1114_semantic_valid) s

theorem lpqOrder10Cert1114_real_primal_bound (x : Fin lpqOrder10Cert1114.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1114 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1114 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1114 lpqOrder10Cert1114_valid x h

def lpqOrder10Cert1115 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3216,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 5, 5, 1, 3, 1, 4, 2, 0, 2, 4, 5, 5, 1, 3, 1, 4, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 3, 5, 1, 3, 2, 5, 5, 3, 3, 0, 2, 6, 2, 4, 1, 5, 5, 3, 3, 2, 0, 6, 2, 4, 1, 1, 1, 3, 5, 6, 6, 0, 4, 2, 5, 3, 3, 1, 1, 2, 2, 4, 0, 2, 1, 1, 1, 1, 3, 4, 4, 2, 2, 0, 3, 4, 4, 2, 2, 1, 1, 5, 1, 3, 0],
  parents := [0, 6, 8, 7, 9, 9, 0, 2, 0, 7, 6, 1, 8, 7, 9, 9, 1, 2, 1, 7, 8, 8, 2, 7, 9, 9, 0, 2, 2, 7, 8, 8, 7, 3, 9, 9, 0, 3, 2, 7, 8, 8, 7, 7, 4, 9, 0, 9, 2, 4, 8, 8, 7, 7, 9, 5, 0, 9, 2, 5, 6, 6, 8, 7, 9, 9, 6, 2, 0, 7, 8, 8, 7, 7, 9, 9, 0, 7, 2, 7, 8, 8, 8, 7, 9, 9, 0, 2, 8, 7, 8, 8, 7, 7, 9, 9, 0, 9, 2, 9],
  demands := [(0, 3), (0, 9), (1, 3), (1, 9), (4, 6), (4, 8), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1115_valid : lpqSparseCertificateCheck lpqOrder10Cert1115 = true := by
  decide +kernel

theorem lpqOrder10Cert1115_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1115 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1115_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1115.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1115 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1115 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1115 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1115 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1115 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1115 lpqOrder10Cert1115_semantic_valid) s

theorem lpqOrder10Cert1115_real_primal_bound (x : Fin lpqOrder10Cert1115.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1115 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1115 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1115 lpqOrder10Cert1115_valid x h

def lpqOrder10Cert1116 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3220,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 8), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 3, 4, 1, 1, 2, 3, 2, 2, 0, 3, 3, 2, 3, 1, 2, 1, 3, 3, 3, 0, 2, 3, 2, 4, 1, 2, 3, 3, 3, 2, 0, 3, 2, 4, 1, 2, 4, 4, 2, 3, 3, 0, 3, 3, 2, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 4, 4, 3, 2, 0, 3, 2, 2, 2, 2, 1, 1, 2, 1, 3, 0, 1, 3, 3, 1, 2, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 8, 6, 1, 7, 8, 8, 9, 1, 1, 6, 8, 7, 7, 2, 8, 8, 9, 0, 2, 9, 2, 6, 6, 9, 3, 8, 9, 8, 0, 3, 8, 6, 6, 9, 8, 4, 9, 8, 0, 4, 8, 7, 7, 9, 8, 8, 5, 8, 2, 9, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 8, 7, 7, 7, 8, 8, 9, 0, 7, 6, 2, 6, 6, 9, 8, 8, 9, 8, 0, 8, 8, 7, 7, 9, 8, 8, 9, 8, 2, 9, 9],
  demands := [(0, 5), (1, 5), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1116_valid : lpqSparseCertificateCheck lpqOrder10Cert1116 = true := by
  decide +kernel

theorem lpqOrder10Cert1116_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1116 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1116_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1116.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1116 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1116 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1116 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1116 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1116 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1116 lpqOrder10Cert1116_semantic_valid) s

theorem lpqOrder10Cert1116_real_primal_bound (x : Fin lpqOrder10Cert1116.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1116 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1116 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1116 lpqOrder10Cert1116_valid x h

def lpqOrder10Cert1117 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3222,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 3, 1, 2, 2, 0, 2, 4, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 3, 3, 1, 3, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 8, 7, 9, 9, 0, 9, 0, 6, 6, 1, 8, 7, 9, 9, 1, 9, 1, 6, 8, 8, 2, 7, 9, 9, 9, 2, 2, 7, 8, 8, 7, 3, 9, 9, 9, 3, 2, 7, 6, 6, 7, 7, 4, 9, 9, 9, 9, 4, 6, 6, 7, 7, 9, 5, 9, 9, 9, 5, 6, 6, 8, 7, 9, 9, 6, 9, 0, 6, 8, 8, 7, 7, 9, 9, 9, 7, 2, 7, 8, 8, 8, 7, 9, 9, 0, 2, 8, 8, 6, 6, 7, 7, 9, 9, 9, 9, 9, 9],
  demands := [(0, 3), (1, 3)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1117_valid : lpqSparseCertificateCheck lpqOrder10Cert1117 = true := by
  decide +kernel

theorem lpqOrder10Cert1117_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1117 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1117_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1117.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1117 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1117 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1117 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1117 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1117 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1117 lpqOrder10Cert1117_semantic_valid) s

theorem lpqOrder10Cert1117_real_primal_bound (x : Fin lpqOrder10Cert1117.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1117 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1117 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1117 lpqOrder10Cert1117_valid x h

def lpqOrder10Cert1118 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3225,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 0, 6, 1, 8, 8, 9, 9, 1, 2, 1, 1, 8, 8, 2, 7, 9, 9, 0, 2, 2, 2, 8, 8, 7, 3, 9, 9, 0, 3, 3, 2, 9, 9, 9, 8, 4, 9, 0, 2, 0, 4, 9, 9, 9, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 0, 8, 8, 7, 7, 9, 9, 0, 7, 2, 2, 8, 8, 8, 8, 9, 9, 0, 2, 8, 0, 9, 9, 9, 8, 9, 9, 0, 2, 0, 9],
  demands := [(3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1118_valid : lpqSparseCertificateCheck lpqOrder10Cert1118 = true := by
  decide +kernel

theorem lpqOrder10Cert1118_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1118 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1118_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1118.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1118 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1118 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1118 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1118 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1118 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1118 lpqOrder10Cert1118_semantic_valid) s

theorem lpqOrder10Cert1118_real_primal_bound (x : Fin lpqOrder10Cert1118.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1118 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1118 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1118 lpqOrder10Cert1118_valid x h

def lpqOrder10Cert1119 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3226,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 0, 6, 1, 8, 8, 9, 9, 1, 2, 1, 1, 8, 8, 2, 7, 9, 9, 0, 2, 2, 2, 8, 8, 7, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 2, 0, 4, 9, 9, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 0, 8, 8, 7, 7, 9, 9, 0, 7, 2, 2, 8, 8, 8, 8, 9, 9, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1119_valid : lpqSparseCertificateCheck lpqOrder10Cert1119 = true := by
  decide +kernel

theorem lpqOrder10Cert1119_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1119 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1119_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1119.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1119 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1119 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1119 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1119 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1119 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1119 lpqOrder10Cert1119_semantic_valid) s

theorem lpqOrder10Cert1119_real_primal_bound (x : Fin lpqOrder10Cert1119.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1119 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1119 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1119 lpqOrder10Cert1119_valid x h

def lpqOrder10Cert1120 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3236,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 6, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 4, 6, 2, 4, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 5, 1, 3, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 7, 8, 8, 9, 1, 1, 1, 3, 7, 7, 2, 8, 8, 9, 0, 2, 0, 3, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 3, 8, 8, 7, 9, 8, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 8, 8, 7, 9, 8, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1120_valid : lpqSparseCertificateCheck lpqOrder10Cert1120 = true := by
  decide +kernel

theorem lpqOrder10Cert1120_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1120 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1120_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1120.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1120 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1120 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1120 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1120 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1120 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1120 lpqOrder10Cert1120_semantic_valid) s

theorem lpqOrder10Cert1120_real_primal_bound (x : Fin lpqOrder10Cert1120.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1120 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1120 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1120 lpqOrder10Cert1120_valid x h

def lpqOrder10Cert1121 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3238,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 5, 2, 2, 0, 4, 4, 4, 3, 1, 3, 5, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 5, 5, 1, 1, 3, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 1, 0, 3, 7, 7, 2, 8, 8, 8, 0, 2, 0, 3, 8, 6, 7, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 8, 6, 7, 9, 9, 8, 0, 0, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1121_valid : lpqSparseCertificateCheck lpqOrder10Cert1121 = true := by
  decide +kernel

theorem lpqOrder10Cert1121_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1121 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1121_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1121.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1121 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1121 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1121 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1121 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1121 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1121 lpqOrder10Cert1121_semantic_valid) s

theorem lpqOrder10Cert1121_real_primal_bound (x : Fin lpqOrder10Cert1121.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1121 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1121 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1121 lpqOrder10Cert1121_valid x h

def lpqOrder10Cert1122 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3239,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 5, 1, 1, 3, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 1, 1, 3, 7, 7, 2, 8, 8, 8, 0, 2, 0, 3, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 8, 8, 7, 9, 9, 8, 0, 0, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1122_valid : lpqSparseCertificateCheck lpqOrder10Cert1122 = true := by
  decide +kernel

theorem lpqOrder10Cert1122_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1122 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1122_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1122.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1122 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1122 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1122 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1122 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1122 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1122 lpqOrder10Cert1122_semantic_valid) s

theorem lpqOrder10Cert1122_real_primal_bound (x : Fin lpqOrder10Cert1122.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1122 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1122 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1122 lpqOrder10Cert1122_valid x h

def lpqOrder10Cert1123 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3241,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 4, 4, 6, 1, 1, 3, 5, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 6, 4, 2, 4, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 3, 1, 3, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 7, 8, 8, 9, 1, 1, 0, 3, 7, 7, 2, 8, 8, 9, 0, 2, 2, 3, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 3, 8, 6, 8, 9, 8, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 6, 8, 8, 8, 9, 0, 0, 8, 3, 8, 6, 8, 9, 8, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 3), (1, 4), (1, 5), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ))), (3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1123_valid : lpqSparseCertificateCheck lpqOrder10Cert1123 = true := by
  decide +kernel

theorem lpqOrder10Cert1123_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1123 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1123_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1123.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1123 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1123 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1123 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1123 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1123 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1123 lpqOrder10Cert1123_semantic_valid) s

theorem lpqOrder10Cert1123_real_primal_bound (x : Fin lpqOrder10Cert1123.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1123 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1123 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1123 lpqOrder10Cert1123_valid x h

def lpqOrder10Cert1124 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3242,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 4, 2, 4, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 3, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 7, 8, 8, 9, 1, 1, 1, 3, 7, 7, 2, 8, 8, 9, 0, 2, 2, 3, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 3, 8, 8, 8, 9, 8, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 7, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 8, 8, 8, 9, 8, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1124_valid : lpqSparseCertificateCheck lpqOrder10Cert1124 = true := by
  decide +kernel

theorem lpqOrder10Cert1124_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1124 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1124_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1124.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1124 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1124 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1124 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1124 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1124 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1124 lpqOrder10Cert1124_semantic_valid) s

theorem lpqOrder10Cert1124_real_primal_bound (x : Fin lpqOrder10Cert1124.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1124 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1124 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1124 lpqOrder10Cert1124_valid x h

def lpqOrder10Cert1125 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3243,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 5, 2, 0, 2, 4, 4, 4, 1, 1, 3, 5, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 4, 4, 2, 0, 2, 2, 5, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 5, 5, 5, 0, 2, 4, 6, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 5, 5, 3, 1, 1, 3, 6, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 2, 3, 6, 1, 7, 8, 8, 8, 1, 1, 2, 3, 7, 7, 2, 8, 8, 8, 0, 2, 2, 3, 7, 7, 8, 3, 8, 8, 0, 2, 3, 3, 7, 7, 8, 8, 4, 8, 0, 2, 4, 4, 7, 7, 8, 8, 8, 5, 0, 2, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 2, 3, 7, 7, 7, 8, 8, 8, 0, 7, 2, 3, 7, 7, 8, 8, 8, 8, 0, 2, 8, 3, 7, 7, 8, 9, 9, 8, 0, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1125_valid : lpqSparseCertificateCheck lpqOrder10Cert1125 = true := by
  decide +kernel

theorem lpqOrder10Cert1125_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1125 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1125_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1125.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1125 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1125 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1125 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1125 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1125 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1125 lpqOrder10Cert1125_semantic_valid) s

theorem lpqOrder10Cert1125_real_primal_bound (x : Fin lpqOrder10Cert1125.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1125 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1125 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1125 lpqOrder10Cert1125_valid x h

def lpqOrder10Cert1126 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3244,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 3, 5, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 5, 3, 1, 1, 3, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 1, 0, 3, 7, 7, 2, 8, 8, 8, 0, 2, 2, 3, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 6, 8, 8, 8, 8, 0, 0, 8, 3, 8, 6, 8, 9, 9, 8, 0, 0, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1126_valid : lpqSparseCertificateCheck lpqOrder10Cert1126 = true := by
  decide +kernel

theorem lpqOrder10Cert1126_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1126 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1126_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1126.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1126 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1126 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1126 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1126 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1126 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1126 lpqOrder10Cert1126_semantic_valid) s

theorem lpqOrder10Cert1126_real_primal_bound (x : Fin lpqOrder10Cert1126.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1126 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1126 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1126 lpqOrder10Cert1126_valid x h

def lpqOrder10Cert1127 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3245,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 3, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 1, 1, 3, 7, 7, 2, 8, 8, 8, 0, 2, 2, 3, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 7, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 3, 8, 8, 8, 9, 9, 8, 0, 0, 3, 9],
  demands := [(6, 9), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1127_valid : lpqSparseCertificateCheck lpqOrder10Cert1127 = true := by
  decide +kernel

theorem lpqOrder10Cert1127_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1127 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1127_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1127.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1127 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1127 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1127 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1127 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1127 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1127 lpqOrder10Cert1127_semantic_valid) s

theorem lpqOrder10Cert1127_real_primal_bound (x : Fin lpqOrder10Cert1127.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1127 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1127 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1127 lpqOrder10Cert1127_valid x h

def lpqOrder10Cert1128 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3249,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 5, 1, 1, 4, 2, 2, 0, 4, 3, 3, 5, 1, 3, 4, 2, 2, 4, 0, 5, 5, 7, 3, 1, 6, 4, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 5, 5, 7, 2, 2, 0, 4, 6, 1, 3, 1, 1, 3, 2, 2, 4, 0, 2, 3, 1, 1, 3, 1, 4, 4, 6, 2, 0, 5, 3, 4, 4, 6, 1, 1, 1, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0],
  parents := [0, 6, 7, 9, 9, 8, 0, 0, 3, 6, 6, 1, 7, 9, 9, 8, 1, 0, 3, 6, 7, 6, 2, 9, 9, 8, 0, 2, 3, 6, 6, 6, 7, 3, 8, 8, 9, 0, 3, 3, 6, 6, 7, 8, 4, 8, 9, 0, 4, 4, 6, 6, 7, 8, 8, 5, 9, 0, 5, 3, 6, 6, 7, 9, 9, 8, 6, 0, 3, 6, 7, 6, 7, 9, 9, 8, 0, 7, 3, 6, 6, 6, 7, 8, 8, 8, 9, 0, 8, 3, 6, 6, 7, 9, 9, 8, 9, 0, 3, 9],
  demands := [(0, 8), (1, 2), (1, 8), (2, 8), (2, 9), (3, 7), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25, 49],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ))), (445, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1128_valid : lpqSparseCertificateCheck lpqOrder10Cert1128 = true := by
  decide +kernel

theorem lpqOrder10Cert1128_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1128 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1128_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1128.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1128 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1128 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1128 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1128 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1128 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1128 lpqOrder10Cert1128_semantic_valid) s

theorem lpqOrder10Cert1128_real_primal_bound (x : Fin lpqOrder10Cert1128.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1128 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1128 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1128 lpqOrder10Cert1128_valid x h

def lpqOrder10Cert1129 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3250,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 5, 5, 5, 3, 1, 4, 6, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 4, 2, 0, 3, 5, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 4, 4, 6, 1, 1, 3, 3, 5, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 3, 6, 1, 7, 8, 8, 8, 1, 1, 6, 3, 7, 7, 2, 8, 8, 8, 0, 2, 6, 3, 6, 6, 7, 3, 8, 8, 8, 0, 3, 3, 6, 6, 7, 8, 4, 8, 8, 0, 4, 4, 6, 6, 7, 8, 8, 5, 8, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 3, 7, 7, 7, 8, 8, 8, 0, 7, 6, 3, 6, 6, 7, 8, 8, 8, 8, 0, 8, 3, 6, 6, 7, 9, 9, 8, 8, 0, 3, 9],
  demands := [(0, 9), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1129_valid : lpqSparseCertificateCheck lpqOrder10Cert1129 = true := by
  decide +kernel

theorem lpqOrder10Cert1129_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1129 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1129_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1129.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1129 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1129 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1129 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1129 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1129 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1129 lpqOrder10Cert1129_semantic_valid) s

theorem lpqOrder10Cert1129_real_primal_bound (x : Fin lpqOrder10Cert1129.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1129 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1129 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1129 lpqOrder10Cert1129_valid x h

def lpqOrder10Cert1130 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3255,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 5, 5, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 3, 3, 3, 5, 2, 0, 4, 2, 4, 1, 1, 1, 3, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 3, 1, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 7, 6, 1, 7, 8, 9, 9, 1, 1, 1, 7, 7, 7, 2, 8, 9, 9, 0, 2, 0, 7, 8, 8, 7, 3, 9, 9, 0, 0, 3, 7, 7, 7, 7, 8, 4, 9, 0, 9, 0, 4, 7, 7, 7, 8, 9, 5, 0, 9, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 7, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 7, 8, 9, 9, 0, 0, 8, 7, 7, 7, 7, 8, 9, 9, 0, 9, 0, 9],
  demands := [(2, 3), (3, 9), (4, 6), (4, 8), (5, 6), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(282, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1130_valid : lpqSparseCertificateCheck lpqOrder10Cert1130 = true := by
  decide +kernel

theorem lpqOrder10Cert1130_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1130 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1130_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1130.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1130 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1130 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1130 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1130 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1130 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1130 lpqOrder10Cert1130_semantic_valid) s

theorem lpqOrder10Cert1130_real_primal_bound (x : Fin lpqOrder10Cert1130.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1130 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1130 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1130 lpqOrder10Cert1130_valid x h

def lpqOrder10Cert1131 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3256,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 7), (4, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 5, 5, 2, 4, 1, 4, 1, 3, 3, 5, 0, 2, 3, 3, 4, 1, 4, 2, 3, 5, 2, 0, 3, 3, 4, 1, 4, 2, 2, 2, 3, 3, 0, 2, 3, 2, 1, 1, 2, 4, 3, 3, 2, 0, 3, 2, 3, 1, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 4, 1, 1, 2, 2, 3, 0, 3, 1, 1, 1, 4, 4, 1, 3, 2, 3, 0, 2, 1, 3, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 9, 0, 0, 6, 1, 7, 7, 8, 9, 1, 9, 1, 0, 9, 6, 2, 7, 9, 9, 0, 2, 0, 7, 9, 6, 7, 3, 9, 9, 0, 3, 0, 7, 8, 8, 7, 7, 4, 9, 0, 9, 4, 4, 9, 6, 7, 7, 9, 5, 0, 9, 0, 5, 6, 6, 7, 7, 8, 9, 6, 9, 0, 0, 9, 6, 7, 7, 9, 9, 0, 7, 0, 7, 8, 8, 7, 7, 8, 9, 0, 9, 8, 0, 9, 6, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(1, 5), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1131_valid : lpqSparseCertificateCheck lpqOrder10Cert1131 = true := by
  decide +kernel

theorem lpqOrder10Cert1131_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1131 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1131_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1131.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1131 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1131 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1131 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1131 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1131 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1131 lpqOrder10Cert1131_semantic_valid) s

theorem lpqOrder10Cert1131_real_primal_bound (x : Fin lpqOrder10Cert1131.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1131 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1131 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1131 lpqOrder10Cert1131_valid x h

def lpqOrder10Cert1132 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3257,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 3, 3, 3, 3, 2, 0, 4, 4, 2, 1, 1, 1, 3, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 8, 6, 1, 7, 8, 9, 9, 1, 1, 1, 8, 7, 7, 2, 8, 9, 9, 0, 2, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 8, 8, 8, 8, 4, 9, 0, 0, 9, 4, 8, 8, 8, 8, 9, 5, 0, 0, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 8, 7, 7, 7, 8, 9, 9, 0, 7, 0, 8, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 8, 8, 8, 8, 9, 9, 0, 0, 9, 9],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1132_valid : lpqSparseCertificateCheck lpqOrder10Cert1132 = true := by
  decide +kernel

theorem lpqOrder10Cert1132_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1132 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1132_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1132.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1132 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1132 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1132 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1132 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1132 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1132 lpqOrder10Cert1132_semantic_valid) s

theorem lpqOrder10Cert1132_real_primal_bound (x : Fin lpqOrder10Cert1132.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1132 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1132 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1132 lpqOrder10Cert1132_valid x h

def lpqOrder10Cert1133 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3259,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 2, 2, 0, 6, 6, 5, 1, 3, 5, 2, 4, 4, 6, 0, 2, 3, 5, 3, 1, 2, 4, 4, 6, 2, 0, 3, 5, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 5, 5, 4, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 7, 9, 9, 0, 1, 0, 0, 8, 1, 7, 7, 9, 9, 0, 1, 1, 0, 8, 7, 2, 7, 9, 9, 0, 2, 2, 0, 8, 7, 7, 3, 9, 9, 0, 3, 1, 0, 9, 8, 8, 7, 4, 9, 0, 1, 0, 4, 9, 8, 8, 7, 9, 5, 0, 1, 0, 5, 6, 8, 8, 7, 9, 9, 6, 1, 0, 0, 8, 7, 7, 7, 9, 9, 0, 7, 1, 0, 8, 8, 8, 7, 9, 9, 0, 1, 8, 0, 9, 8, 8, 7, 9, 9, 0, 1, 0, 9],
  demands := [(0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(199, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1133_valid : lpqSparseCertificateCheck lpqOrder10Cert1133 = true := by
  decide +kernel

theorem lpqOrder10Cert1133_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1133 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1133_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1133.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1133 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1133 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1133 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1133 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1133 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1133 lpqOrder10Cert1133_semantic_valid) s

theorem lpqOrder10Cert1133_real_primal_bound (x : Fin lpqOrder10Cert1133.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1133 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1133 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1133 lpqOrder10Cert1133_valid x h

def lpqOrder10Cert1134 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3261,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (8, 9)],
  sideColors := [0, 0, 1, 1, 0, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 3, 1, 4, 1, 2, 2, 0, 3, 3, 2, 3, 1, 4, 1, 2, 3, 3, 0, 2, 3, 2, 4, 1, 2, 1, 3, 3, 2, 0, 3, 2, 4, 1, 2, 1, 2, 2, 3, 3, 0, 3, 3, 4, 1, 2, 3, 3, 2, 2, 3, 0, 4, 3, 2, 1, 1, 1, 4, 4, 3, 4, 0, 5, 2, 3, 4, 4, 1, 1, 4, 3, 5, 0, 3, 2, 1, 1, 2, 2, 1, 2, 2, 3, 0, 1, 2, 2, 1, 1, 2, 1, 3, 2, 1, 0],
  parents := [0, 6, 9, 9, 8, 9, 0, 2, 0, 8, 6, 1, 9, 9, 8, 9, 1, 2, 1, 8, 8, 8, 2, 7, 8, 9, 0, 2, 9, 2, 8, 8, 7, 3, 8, 9, 0, 3, 9, 3, 8, 8, 9, 9, 4, 9, 0, 2, 4, 8, 8, 8, 9, 9, 8, 5, 0, 2, 9, 5, 6, 6, 9, 9, 8, 9, 6, 2, 0, 8, 8, 8, 7, 7, 8, 9, 0, 7, 9, 2, 8, 8, 9, 9, 8, 9, 0, 2, 8, 8, 8, 8, 9, 9, 8, 9, 0, 2, 9, 9],
  demands := [(0, 7), (1, 7), (2, 6), (3, 6), (4, 7), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1134_valid : lpqSparseCertificateCheck lpqOrder10Cert1134 = true := by
  decide +kernel

theorem lpqOrder10Cert1134_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1134 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1134_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1134.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1134 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1134 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1134 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1134 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1134 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1134 lpqOrder10Cert1134_semantic_valid) s

theorem lpqOrder10Cert1134_real_primal_bound (x : Fin lpqOrder10Cert1134.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1134 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1134 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1134 lpqOrder10Cert1134_valid x h

def lpqOrder10Cert1135 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3263,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 3, 6, 1, 7, 8, 8, 8, 1, 1, 6, 3, 7, 7, 2, 8, 8, 8, 0, 2, 7, 3, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 3, 7, 7, 7, 8, 8, 8, 0, 7, 7, 3, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 6, 6, 7, 9, 9, 8, 8, 8, 3, 9],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1135_valid : lpqSparseCertificateCheck lpqOrder10Cert1135 = true := by
  decide +kernel

theorem lpqOrder10Cert1135_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1135 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1135_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1135.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1135 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1135 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1135 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1135 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1135 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1135 lpqOrder10Cert1135_semantic_valid) s

theorem lpqOrder10Cert1135_real_primal_bound (x : Fin lpqOrder10Cert1135.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1135 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1135 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1135 lpqOrder10Cert1135_valid x h

def lpqOrder10Cert1136 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3270,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 4, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 9, 7, 8, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 2, 8, 9, 7, 3, 8, 9, 0, 3, 2, 2, 8, 6, 8, 7, 4, 9, 0, 2, 4, 0, 9, 9, 9, 7, 8, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 8, 9, 0, 7, 2, 2, 8, 6, 8, 7, 8, 9, 0, 2, 8, 0, 9, 9, 9, 7, 8, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (1, 4), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1136_valid : lpqSparseCertificateCheck lpqOrder10Cert1136 = true := by
  decide +kernel

theorem lpqOrder10Cert1136_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1136 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1136_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1136.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1136 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1136 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1136 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1136 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1136 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1136 lpqOrder10Cert1136_semantic_valid) s

theorem lpqOrder10Cert1136_real_primal_bound (x : Fin lpqOrder10Cert1136.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1136 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1136 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1136 lpqOrder10Cert1136_valid x h

def lpqOrder10Cert1137 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3271,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 4, 2, 4, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 4, 2, 4, 0, 6, 3, 3, 1, 5, 4, 2, 4, 2, 6, 0, 3, 3, 5, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 5, 2, 2, 0, 4, 3, 1, 3, 1, 5, 1, 2, 2, 4, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 1, 6, 1, 8, 9, 8, 9, 1, 3, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 3, 8, 9, 7, 3, 8, 9, 1, 3, 2, 3, 8, 6, 8, 7, 4, 9, 0, 2, 4, 1, 6, 9, 7, 9, 8, 5, 1, 3, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 1, 8, 9, 7, 7, 8, 9, 0, 7, 2, 3, 8, 6, 8, 7, 8, 9, 0, 2, 8, 1, 6, 9, 7, 9, 8, 9, 1, 3, 0, 9],
  demands := [(0, 3), (0, 5), (1, 2), (1, 4), (2, 5), (3, 4), (4, 5), (6, 7), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(309, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1137_valid : lpqSparseCertificateCheck lpqOrder10Cert1137 = true := by
  decide +kernel

theorem lpqOrder10Cert1137_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1137 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1137_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1137.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1137 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1137 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1137 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1137 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1137 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1137 lpqOrder10Cert1137_semantic_valid) s

theorem lpqOrder10Cert1137_real_primal_bound (x : Fin lpqOrder10Cert1137.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1137 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1137 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1137 lpqOrder10Cert1137_valid x h

def lpqOrder10Cert1138 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3272,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 2, 4, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 4, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 8, 9, 1, 3, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 3, 9, 9, 7, 3, 8, 9, 0, 3, 2, 3, 8, 6, 8, 9, 4, 9, 0, 2, 4, 0, 9, 9, 8, 9, 8, 5, 0, 3, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 8, 9, 0, 7, 2, 3, 8, 6, 8, 9, 8, 9, 0, 2, 8, 0, 9, 9, 8, 9, 8, 9, 0, 3, 0, 9],
  demands := [(1, 2), (1, 4), (2, 5), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(202, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1138_valid : lpqSparseCertificateCheck lpqOrder10Cert1138 = true := by
  decide +kernel

theorem lpqOrder10Cert1138_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1138 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1138_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1138.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1138 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1138 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1138 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1138 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1138 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1138 lpqOrder10Cert1138_semantic_valid) s

theorem lpqOrder10Cert1138_real_primal_bound (x : Fin lpqOrder10Cert1138.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1138 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1138 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1138 lpqOrder10Cert1138_valid x h

def lpqOrder10Cert1139 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3273,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 4, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 9, 9, 8, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 2, 9, 9, 7, 3, 8, 9, 0, 3, 2, 3, 8, 6, 8, 9, 4, 9, 0, 2, 4, 0, 9, 9, 9, 9, 8, 5, 0, 2, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 8, 9, 0, 7, 2, 2, 8, 6, 8, 9, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(1, 4), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1139_valid : lpqSparseCertificateCheck lpqOrder10Cert1139 = true := by
  decide +kernel

theorem lpqOrder10Cert1139_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1139 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1139_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1139.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1139 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1139 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1139 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1139 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1139 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1139 lpqOrder10Cert1139_semantic_valid) s

theorem lpqOrder10Cert1139_real_primal_bound (x : Fin lpqOrder10Cert1139.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1139 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1139 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1139 lpqOrder10Cert1139_valid x h

def lpqOrder10Cert1140 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3274,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 2, 2, 1, 5, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 4, 6, 2, 0, 4, 6, 5, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 6, 2, 0, 3, 5, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 5, 4, 0, 2, 4, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 9, 9, 1, 2, 0, 1, 8, 6, 2, 7, 8, 9, 0, 2, 2, 0, 8, 6, 7, 3, 8, 9, 0, 3, 2, 0, 8, 9, 8, 7, 4, 9, 0, 2, 4, 4, 9, 9, 8, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 6, 7, 7, 8, 9, 0, 7, 2, 0, 8, 6, 8, 7, 8, 9, 0, 2, 8, 0, 9, 9, 8, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(70, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1140_valid : lpqSparseCertificateCheck lpqOrder10Cert1140 = true := by
  decide +kernel

theorem lpqOrder10Cert1140_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1140 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1140_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1140.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1140 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1140 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1140 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1140 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1140 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1140 lpqOrder10Cert1140_semantic_valid) s

theorem lpqOrder10Cert1140_real_primal_bound (x : Fin lpqOrder10Cert1140.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1140 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1140 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1140 lpqOrder10Cert1140_valid x h

def lpqOrder10Cert1141 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3275,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 4, 6, 2, 0, 4, 4, 5, 1, 3, 3, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 0, 0, 8, 6, 2, 7, 8, 9, 0, 2, 2, 2, 8, 6, 7, 3, 8, 9, 0, 3, 2, 2, 8, 6, 8, 7, 4, 9, 0, 2, 4, 4, 9, 6, 9, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 6, 7, 7, 8, 9, 0, 7, 2, 2, 8, 6, 8, 7, 8, 9, 0, 2, 8, 0, 9, 6, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((49 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (37, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1141_valid : lpqSparseCertificateCheck lpqOrder10Cert1141 = true := by
  decide +kernel

theorem lpqOrder10Cert1141_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1141 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1141_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1141.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1141 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1141 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1141 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1141 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1141 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1141 lpqOrder10Cert1141_semantic_valid) s

theorem lpqOrder10Cert1141_real_primal_bound (x : Fin lpqOrder10Cert1141.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1141 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1141 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1141 lpqOrder10Cert1141_valid x h

def lpqOrder10Cert1142 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3276,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 1, 6, 1, 9, 7, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 2, 8, 9, 7, 3, 8, 9, 0, 3, 2, 2, 8, 9, 8, 7, 4, 9, 0, 2, 4, 4, 6, 9, 9, 7, 9, 5, 1, 2, 2, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 1, 8, 9, 7, 7, 8, 9, 0, 7, 2, 2, 8, 6, 8, 7, 8, 9, 0, 2, 8, 2, 6, 9, 9, 7, 9, 9, 1, 2, 2, 9],
  demands := [(0, 3), (0, 5), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1142_valid : lpqSparseCertificateCheck lpqOrder10Cert1142 = true := by
  decide +kernel

theorem lpqOrder10Cert1142_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1142 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1142_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1142.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1142 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1142 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1142 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1142 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1142 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1142 lpqOrder10Cert1142_semantic_valid) s

theorem lpqOrder10Cert1142_real_primal_bound (x : Fin lpqOrder10Cert1142.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1142 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1142 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1142 lpqOrder10Cert1142_valid x h

def lpqOrder10Cert1143 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3277,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 9, 7, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 2, 8, 9, 7, 3, 8, 9, 0, 3, 2, 2, 8, 9, 8, 7, 4, 9, 0, 2, 4, 4, 9, 9, 9, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 8, 9, 0, 7, 2, 2, 8, 6, 8, 7, 8, 9, 0, 2, 8, 0, 9, 9, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1143_valid : lpqSparseCertificateCheck lpqOrder10Cert1143 = true := by
  decide +kernel

theorem lpqOrder10Cert1143_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1143 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1143_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1143.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1143 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1143 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1143 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1143 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1143 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1143 lpqOrder10Cert1143_semantic_valid) s

theorem lpqOrder10Cert1143_real_primal_bound (x : Fin lpqOrder10Cert1143.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1143 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1143 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1143 lpqOrder10Cert1143_valid x h

def lpqOrder10Cert1144 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3278,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 1, 6, 1, 8, 9, 9, 9, 1, 3, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 3, 8, 9, 7, 3, 9, 9, 1, 3, 2, 3, 8, 9, 8, 9, 4, 9, 0, 2, 4, 4, 6, 9, 7, 9, 9, 5, 1, 3, 4, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 1, 8, 9, 7, 7, 8, 9, 0, 7, 2, 3, 8, 6, 8, 7, 8, 9, 0, 2, 8, 4, 6, 9, 7, 9, 9, 9, 1, 3, 4, 9],
  demands := [(0, 3), (0, 5), (1, 2), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ))), (478, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1144_valid : lpqSparseCertificateCheck lpqOrder10Cert1144 = true := by
  decide +kernel

theorem lpqOrder10Cert1144_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1144 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1144_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1144.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1144 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1144 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1144 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1144 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1144 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1144 lpqOrder10Cert1144_semantic_valid) s

theorem lpqOrder10Cert1144_real_primal_bound (x : Fin lpqOrder10Cert1144.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1144 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1144 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1144 lpqOrder10Cert1144_valid x h

def lpqOrder10Cert1145 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3279,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 9, 9, 1, 3, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 3, 9, 9, 7, 3, 9, 9, 0, 3, 2, 3, 8, 9, 8, 9, 4, 9, 0, 2, 4, 4, 9, 9, 8, 9, 9, 5, 0, 3, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 8, 9, 0, 7, 2, 3, 8, 6, 8, 9, 8, 9, 0, 2, 8, 0, 9, 9, 8, 9, 9, 9, 0, 3, 0, 9],
  demands := [(1, 2), (2, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1145_valid : lpqSparseCertificateCheck lpqOrder10Cert1145 = true := by
  decide +kernel

theorem lpqOrder10Cert1145_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1145 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1145_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1145.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1145 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1145 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1145 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1145 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1145 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1145 lpqOrder10Cert1145_semantic_valid) s

theorem lpqOrder10Cert1145_real_primal_bound (x : Fin lpqOrder10Cert1145.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1145 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1145 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1145 lpqOrder10Cert1145_valid x h

def lpqOrder10Cert1146 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3280,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 2, 9, 9, 7, 3, 9, 9, 0, 3, 2, 3, 8, 9, 8, 9, 4, 9, 0, 2, 4, 4, 9, 9, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 9, 7, 7, 8, 9, 0, 7, 2, 2, 8, 6, 8, 9, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1146_valid : lpqSparseCertificateCheck lpqOrder10Cert1146 = true := by
  decide +kernel

theorem lpqOrder10Cert1146_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1146 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1146_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1146.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1146 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1146 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1146 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1146 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1146 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1146 lpqOrder10Cert1146_semantic_valid) s

theorem lpqOrder10Cert1146_real_primal_bound (x : Fin lpqOrder10Cert1146.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1146 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1146 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1146 lpqOrder10Cert1146_valid x h

def lpqOrder10Cert1147 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3291,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 4, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 9, 7, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 2, 9, 7, 2, 7, 8, 9, 0, 2, 1, 2, 8, 7, 7, 3, 8, 9, 0, 3, 1, 2, 8, 8, 9, 7, 4, 9, 0, 1, 4, 0, 9, 8, 9, 7, 8, 5, 0, 2, 0, 5, 6, 8, 9, 7, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 2, 8, 8, 9, 7, 8, 9, 0, 1, 8, 0, 9, 8, 9, 7, 8, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (205, ((25 : ℚ) / (2 : ℚ))), (342, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1147_valid : lpqSparseCertificateCheck lpqOrder10Cert1147 = true := by
  decide +kernel

theorem lpqOrder10Cert1147_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1147 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1147_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1147.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1147 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1147 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1147 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1147 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1147 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1147 lpqOrder10Cert1147_semantic_valid) s

theorem lpqOrder10Cert1147_real_primal_bound (x : Fin lpqOrder10Cert1147.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1147 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1147 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1147 lpqOrder10Cert1147_valid x h

def lpqOrder10Cert1148 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3299,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 8, 9, 0, 3, 2, 2, 8, 8, 8, 7, 4, 9, 0, 2, 4, 0, 9, 9, 9, 7, 8, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 7, 8, 9, 0, 2, 8, 0, 9, 9, 9, 7, 8, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1148_valid : lpqSparseCertificateCheck lpqOrder10Cert1148 = true := by
  decide +kernel

theorem lpqOrder10Cert1148_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1148 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1148_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1148.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1148 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1148 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1148 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1148 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1148 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1148 lpqOrder10Cert1148_semantic_valid) s

theorem lpqOrder10Cert1148_real_primal_bound (x : Fin lpqOrder10Cert1148.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1148 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1148 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1148 lpqOrder10Cert1148_valid x h

def lpqOrder10Cert1149 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3300,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 3, 9, 9, 7, 3, 8, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 0, 9, 9, 8, 9, 8, 5, 0, 3, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 3, 8, 8, 8, 9, 8, 9, 0, 2, 8, 0, 9, 9, 8, 9, 8, 9, 0, 3, 0, 9],
  demands := [(2, 5), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1149_valid : lpqSparseCertificateCheck lpqOrder10Cert1149 = true := by
  decide +kernel

theorem lpqOrder10Cert1149_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1149 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1149_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1149.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1149 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1149 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1149 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1149 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1149 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1149 lpqOrder10Cert1149_semantic_valid) s

theorem lpqOrder10Cert1149_real_primal_bound (x : Fin lpqOrder10Cert1149.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1149 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1149 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1149 lpqOrder10Cert1149_valid x h

def lpqOrder10Cert1150 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3301,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 9, 8, 7, 3, 8, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 0, 9, 6, 9, 9, 8, 5, 0, 2, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 9, 8, 9, 0, 2, 8, 0, 9, 6, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(1, 3), (1, 5), (3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1150_valid : lpqSparseCertificateCheck lpqOrder10Cert1150 = true := by
  decide +kernel

theorem lpqOrder10Cert1150_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1150 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1150_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1150.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1150 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1150 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1150 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1150 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1150 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1150 lpqOrder10Cert1150_semantic_valid) s

theorem lpqOrder10Cert1150_real_primal_bound (x : Fin lpqOrder10Cert1150.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1150 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1150 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1150 lpqOrder10Cert1150_valid x h

def lpqOrder10Cert1151 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3302,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 9, 9, 7, 3, 8, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 0, 9, 9, 9, 9, 8, 5, 0, 2, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 9, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(3, 4), (4, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1151_valid : lpqSparseCertificateCheck lpqOrder10Cert1151 = true := by
  decide +kernel

theorem lpqOrder10Cert1151_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1151 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1151_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1151.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1151 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1151 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1151 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1151 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1151 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1151 lpqOrder10Cert1151_semantic_valid) s

theorem lpqOrder10Cert1151_real_primal_bound (x : Fin lpqOrder10Cert1151.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1151 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1151 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1151 lpqOrder10Cert1151_valid x h

end Erdos23
