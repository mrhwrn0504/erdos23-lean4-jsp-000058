module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK8Cert0096 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 227,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 3, 1, 1, 0, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 5, 6, 5, 5, 0, 0, 1, 5, 1, 7, 5, 5, 1, 0, 1, 6, 7, 2, 6, 6, 0, 2, 2, 5, 5, 6, 3, 5, 3, 3, 3, 5, 5, 6, 5, 4, 4, 4, 4, 5, 5, 6, 5, 5, 5, 0, 1, 6, 5, 6, 6, 6, 0, 6, 2, 5, 7, 7, 7, 7, 1, 2, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0096_valid : lpqSparseCertificateCheck lpqK8Cert0096 = true := by
  decide +kernel

theorem lpqK8Cert0096_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0096 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0096_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0096.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0096 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0096 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0096 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0096 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0096 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0096 lpqK8Cert0096_semantic_valid) s

theorem lpqK8Cert0096_real_primal_bound (x : Fin lpqK8Cert0096.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0096 x) :
    lpqSparsePrimalObjective lpqK8Cert0096 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0096 lpqK8Cert0096_valid x h

def lpqK8Cert0097 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 228,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 1, 3, 1, 1, 1, 0, 2, 2, 3, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 5, 5, 5, 0, 2, 0, 7, 1, 6, 6, 6, 2, 1, 1, 5, 6, 2, 5, 5, 2, 2, 2, 5, 6, 5, 3, 5, 3, 3, 3, 5, 6, 5, 5, 4, 4, 4, 4, 5, 7, 5, 5, 5, 5, 2, 0, 7, 6, 6, 6, 6, 2, 6, 1, 7, 7, 7, 7, 7, 0, 1, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0097_valid : lpqSparseCertificateCheck lpqK8Cert0097 = true := by
  decide +kernel

theorem lpqK8Cert0097_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0097 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0097_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0097.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0097 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0097 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0097 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0097 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0097 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0097 lpqK8Cert0097_semantic_valid) s

theorem lpqK8Cert0097_real_primal_bound (x : Fin lpqK8Cert0097.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0097 x) :
    lpqSparsePrimalObjective lpqK8Cert0097 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0097 lpqK8Cert0097_valid x h

def lpqK8Cert0098 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 229,
  edges := [(0, 6), (0, 7), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 3, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 1, 0, 0, 6, 1, 5, 5, 5, 1, 1, 1, 6, 5, 2, 5, 5, 2, 2, 2, 6, 5, 5, 3, 5, 3, 3, 3, 6, 5, 5, 5, 4, 4, 4, 4, 6, 5, 5, 5, 5, 5, 1, 1, 6, 6, 6, 6, 6, 1, 6, 0, 7, 7, 7, 7, 7, 1, 0, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0098_valid : lpqSparseCertificateCheck lpqK8Cert0098 = true := by
  decide +kernel

theorem lpqK8Cert0098_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0098 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0098_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0098.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0098 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0098 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0098 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0098 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0098 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0098 lpqK8Cert0098_semantic_valid) s

theorem lpqK8Cert0098_real_primal_bound (x : Fin lpqK8Cert0098.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0098 x) :
    lpqSparsePrimalObjective lpqK8Cert0098 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0098 lpqK8Cert0098_valid x h

def lpqK8Cert0099 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 230,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 7), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 5, 5, 5, 5, 0, 0, 0, 5, 1, 5, 5, 5, 1, 1, 1, 5, 5, 2, 5, 5, 2, 2, 2, 5, 5, 5, 3, 5, 3, 3, 3, 5, 5, 5, 5, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 0, 0, 6, 6, 6, 6, 6, 0, 6, 0, 7, 7, 7, 7, 7, 0, 0, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0099_valid : lpqSparseCertificateCheck lpqK8Cert0099 = true := by
  decide +kernel

theorem lpqK8Cert0099_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0099 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0099_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0099.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0099 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0099 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0099 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0099 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0099 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0099 lpqK8Cert0099_semantic_valid) s

theorem lpqK8Cert0099_real_primal_bound (x : Fin lpqK8Cert0099.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0099 x) :
    lpqSparsePrimalObjective lpqK8Cert0099 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0099 lpqK8Cert0099_valid x h

def lpqK8Cert0100 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 234,
  edges := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 1, 3, 3, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 4, 0, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 5, 6, 7, 0, 7, 7, 4, 4, 1, 6, 7, 7, 1, 7, 5, 4, 5, 2, 7, 7, 7, 2, 6, 4, 5, 6, 3, 7, 7, 7, 3, 4, 5, 6, 7, 4, 7, 7, 4, 4, 5, 6, 7, 7, 5, 7, 5, 4, 5, 6, 7, 7, 7, 6, 6, 4, 5, 6, 7, 7, 7, 7, 7],
  demands := [(0, 1), (0, 2), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (119, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK8Cert0100_valid : lpqSparseCertificateCheck lpqK8Cert0100 = true := by
  decide +kernel

theorem lpqK8Cert0100_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0100 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0100_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0100.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0100 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0100 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0100 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0100 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0100 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0100 lpqK8Cert0100_semantic_valid) s

theorem lpqK8Cert0100_real_primal_bound (x : Fin lpqK8Cert0100.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0100 x) :
    lpqSparsePrimalObjective lpqK8Cert0100 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0100 lpqK8Cert0100_valid x h

def lpqK8Cert0101 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 236,
  edges := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 5, 3, 4, 1, 4, 2, 3, 5, 0, 4, 3, 4, 1, 3, 2, 3, 4, 0, 3, 2, 3, 1, 2, 4, 3, 3, 0, 3, 2, 2, 1, 1, 4, 2, 3, 0, 3, 1, 2, 4, 1, 3, 2, 3, 0, 2, 1, 2, 3, 1, 2, 1, 2, 0, 1, 3, 2, 2, 1, 2, 1, 1, 0],
  parents := [0, 5, 6, 7, 0, 7, 4, 6, 4, 1, 6, 7, 6, 1, 7, 5, 4, 5, 2, 7, 6, 7, 2, 6, 4, 5, 6, 3, 6, 7, 7, 3, 4, 5, 6, 7, 4, 7, 4, 6, 4, 5, 6, 7, 6, 5, 7, 5, 4, 5, 6, 7, 6, 7, 6, 6, 4, 5, 6, 7, 6, 7, 7, 7],
  demands := [(0, 3), (0, 5), (1, 2), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(85, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0101_valid : lpqSparseCertificateCheck lpqK8Cert0101 = true := by
  decide +kernel

theorem lpqK8Cert0101_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0101 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0101_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0101.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0101 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0101 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0101 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0101 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0101 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0101 lpqK8Cert0101_semantic_valid) s

theorem lpqK8Cert0101_real_primal_bound (x : Fin lpqK8Cert0101.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0101 x) :
    lpqSparsePrimalObjective lpqK8Cert0101 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0101 lpqK8Cert0101_valid x h

def lpqK8Cert0102 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 238,
  edges := [(0, 3), (1, 4), (2, 7), (3, 5), (4, 7), (5, 6), (6, 7)],
  sideColors := [0, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 6, 5, 1, 5, 2, 3, 4, 6, 0, 3, 5, 1, 4, 3, 2, 5, 3, 0, 4, 2, 3, 2, 1, 1, 5, 4, 0, 4, 1, 2, 3, 5, 1, 2, 4, 0, 3, 2, 1, 2, 4, 3, 1, 3, 0, 1, 2, 3, 3, 2, 2, 2, 1, 0, 1, 4, 2, 1, 3, 1, 2, 1, 0],
  parents := [0, 4, 7, 0, 7, 3, 5, 6, 3, 1, 7, 5, 1, 6, 7, 4, 3, 4, 2, 5, 7, 6, 7, 2, 3, 4, 7, 3, 7, 3, 5, 6, 3, 4, 7, 5, 4, 6, 7, 4, 3, 4, 7, 5, 7, 5, 5, 6, 3, 4, 7, 5, 7, 6, 6, 6, 3, 4, 7, 5, 7, 6, 7, 7],
  demands := [(0, 1), (0, 7), (1, 5), (2, 3), (3, 4)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(75, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0102_valid : lpqSparseCertificateCheck lpqK8Cert0102 = true := by
  decide +kernel

theorem lpqK8Cert0102_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0102 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0102_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0102.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0102 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0102 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0102 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0102 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0102 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0102 lpqK8Cert0102_semantic_valid) s

theorem lpqK8Cert0102_real_primal_bound (x : Fin lpqK8Cert0102.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0102 x) :
    lpqSparsePrimalObjective lpqK8Cert0102 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0102 lpqK8Cert0102_valid x h

def lpqK8Cert0103 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 239,
  edges := [(0, 3), (1, 6), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 0, 1, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 4, 3, 3, 2, 4, 0, 3, 3, 2, 3, 1, 2, 3, 3, 0, 2, 3, 2, 2, 1, 1, 3, 2, 0, 3, 2, 2, 1, 4, 2, 3, 3, 0, 1, 1, 2, 3, 3, 2, 2, 1, 0, 2, 1, 3, 1, 2, 2, 1, 2, 0, 1, 2, 2, 1, 1, 2, 1, 1, 0],
  parents := [0, 6, 7, 0, 5, 7, 7, 3, 3, 1, 7, 7, 6, 4, 1, 6, 3, 6, 2, 7, 5, 7, 7, 2, 3, 6, 7, 3, 5, 7, 7, 3, 3, 6, 7, 7, 4, 4, 4, 5, 3, 6, 7, 7, 5, 5, 4, 5, 3, 6, 7, 7, 6, 4, 6, 6, 3, 6, 7, 7, 5, 7, 7, 7],
  demands := [(0, 1), (0, 4)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0103_valid : lpqSparseCertificateCheck lpqK8Cert0103 = true := by
  decide +kernel

theorem lpqK8Cert0103_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0103 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0103_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0103.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0103 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0103 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0103 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0103 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0103 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0103 lpqK8Cert0103_semantic_valid) s

theorem lpqK8Cert0103_real_primal_bound (x : Fin lpqK8Cert0103.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0103 x) :
    lpqSparsePrimalObjective lpqK8Cert0103 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0103 lpqK8Cert0103_valid x h

def lpqK8Cert0104 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 245,
  edges := [(0, 4), (1, 5), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 1, 2, 2, 3, 3, 0, 4, 3, 2, 1, 3, 2, 3, 4, 0, 3, 2, 3, 1, 2, 4, 3, 3, 0, 3, 2, 2, 1, 1, 2, 2, 3, 0, 1, 1, 2, 2, 1, 3, 2, 1, 0, 2, 1, 2, 3, 1, 2, 1, 2, 0, 1, 3, 2, 2, 1, 2, 1, 1, 0],
  parents := [0, 5, 6, 7, 0, 4, 4, 5, 4, 1, 6, 7, 5, 1, 4, 5, 4, 5, 2, 7, 6, 4, 2, 6, 4, 5, 6, 3, 5, 7, 7, 3, 4, 5, 6, 7, 4, 4, 4, 5, 4, 5, 6, 7, 5, 5, 4, 5, 4, 5, 6, 7, 6, 4, 6, 6, 4, 5, 6, 7, 5, 7, 7, 7],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0104_valid : lpqSparseCertificateCheck lpqK8Cert0104 = true := by
  decide +kernel

theorem lpqK8Cert0104_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0104 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0104_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0104.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0104 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0104 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0104 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0104 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0104 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0104 lpqK8Cert0104_semantic_valid) s

theorem lpqK8Cert0104_real_primal_bound (x : Fin lpqK8Cert0104.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0104 x) :
    lpqSparsePrimalObjective lpqK8Cert0104 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0104 lpqK8Cert0104_valid x h

def lpqK8Cert0105 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 246,
  edges := [(0, 4), (1, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 1, 3, 2, 2, 4, 0, 3, 3, 3, 1, 2, 2, 3, 3, 0, 2, 2, 2, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 0, 1, 1, 2, 2, 3, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 5, 7, 6, 0, 6, 4, 4, 4, 1, 7, 6, 6, 1, 5, 5, 4, 5, 2, 7, 7, 7, 3, 2, 4, 5, 7, 3, 6, 6, 3, 3, 4, 5, 7, 6, 4, 6, 4, 4, 4, 5, 7, 6, 6, 5, 5, 5, 4, 5, 7, 6, 6, 6, 6, 3, 4, 5, 7, 7, 7, 7, 3, 7],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0105_valid : lpqSparseCertificateCheck lpqK8Cert0105 = true := by
  decide +kernel

theorem lpqK8Cert0105_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0105 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0105_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0105.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0105 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0105 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0105 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0105 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0105 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0105 lpqK8Cert0105_semantic_valid) s

theorem lpqK8Cert0105_real_primal_bound (x : Fin lpqK8Cert0105.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0105 x) :
    lpqSparsePrimalObjective lpqK8Cert0105 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0105 lpqK8Cert0105_valid x h

def lpqK8Cert0106 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 247,
  edges := [(0, 3), (1, 5), (2, 6), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  sideColors := [0, 1, 0, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 5, 4, 1, 3, 4, 3, 2, 5, 0, 3, 4, 2, 1, 2, 3, 4, 3, 0, 3, 3, 2, 1, 2, 1, 4, 3, 0, 2, 3, 2, 1, 3, 2, 3, 2, 0, 1, 2, 1, 4, 1, 2, 3, 1, 0, 1, 2, 3, 2, 1, 2, 2, 1, 0, 1, 2, 3, 2, 1, 1, 2, 1, 0],
  parents := [0, 5, 6, 0, 7, 4, 7, 3, 3, 1, 6, 7, 5, 1, 5, 4, 3, 5, 2, 7, 5, 6, 2, 6, 3, 5, 6, 3, 7, 4, 7, 3, 3, 5, 6, 7, 4, 4, 5, 4, 3, 5, 6, 7, 5, 5, 5, 4, 3, 5, 6, 7, 5, 6, 6, 6, 3, 5, 6, 7, 7, 4, 7, 7],
  demands := [(0, 2), (0, 5), (1, 3)],
  weights := [25, 25, 25],
  dualCuts := [(123, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0106_valid : lpqSparseCertificateCheck lpqK8Cert0106 = true := by
  decide +kernel

theorem lpqK8Cert0106_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0106 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0106_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0106.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0106 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0106 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0106 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0106 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0106 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0106 lpqK8Cert0106_semantic_valid) s

theorem lpqK8Cert0106_real_primal_bound (x : Fin lpqK8Cert0106.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0106 x) :
    lpqSparsePrimalObjective lpqK8Cert0106 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0106 lpqK8Cert0106_valid x h

def lpqK8Cert0107 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 248,
  edges := [(0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 5, 5, 1, 4, 4, 2, 3, 5, 0, 4, 4, 1, 3, 3, 2, 5, 4, 0, 4, 3, 1, 3, 2, 1, 4, 4, 0, 3, 3, 1, 2, 4, 1, 3, 3, 0, 2, 2, 1, 4, 3, 1, 3, 2, 0, 2, 1, 2, 3, 3, 1, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 0],
  parents := [0, 4, 5, 0, 7, 7, 3, 6, 3, 1, 5, 6, 1, 7, 7, 4, 3, 4, 2, 6, 7, 2, 7, 5, 3, 4, 5, 3, 7, 7, 3, 6, 3, 4, 5, 6, 4, 7, 7, 4, 3, 4, 5, 6, 7, 5, 7, 5, 3, 4, 5, 6, 7, 7, 6, 6, 3, 4, 5, 6, 7, 7, 7, 7],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 3)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (2 : ℚ))), (18, ((25 : ℚ) / (2 : ℚ))), (91, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqK8Cert0107_valid : lpqSparseCertificateCheck lpqK8Cert0107 = true := by
  decide +kernel

theorem lpqK8Cert0107_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0107 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0107_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0107.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0107 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0107 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0107 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0107 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0107 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0107 lpqK8Cert0107_semantic_valid) s

theorem lpqK8Cert0107_real_primal_bound (x : Fin lpqK8Cert0107.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0107 x) :
    lpqSparsePrimalObjective lpqK8Cert0107 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0107 lpqK8Cert0107_valid x h

def lpqK8Cert0108 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 254,
  edges := [(0, 6), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 5, 2, 2, 3, 3, 1, 4, 5, 0, 3, 3, 2, 2, 4, 1, 2, 3, 0, 2, 1, 3, 1, 2, 2, 3, 2, 0, 3, 1, 1, 2, 3, 2, 1, 3, 0, 2, 2, 1, 3, 2, 3, 1, 2, 0, 2, 1, 1, 4, 1, 1, 2, 2, 0, 3, 4, 1, 2, 2, 1, 1, 3, 0],
  parents := [0, 7, 6, 6, 2, 3, 0, 4, 6, 1, 4, 5, 7, 7, 2, 1, 6, 7, 2, 6, 2, 7, 2, 4, 6, 7, 6, 3, 7, 3, 3, 5, 6, 7, 4, 6, 4, 7, 2, 4, 6, 7, 6, 5, 7, 5, 3, 5, 6, 7, 6, 6, 2, 3, 6, 4, 6, 7, 4, 5, 7, 7, 2, 7],
  demands := [(0, 7), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0108_valid : lpqSparseCertificateCheck lpqK8Cert0108 = true := by
  decide +kernel

theorem lpqK8Cert0108_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0108 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0108_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0108.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0108 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0108 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0108 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0108 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0108 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0108 lpqK8Cert0108_semantic_valid) s

theorem lpqK8Cert0108_real_primal_bound (x : Fin lpqK8Cert0108.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0108 x) :
    lpqSparsePrimalObjective lpqK8Cert0108 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0108 lpqK8Cert0108_valid x h

def lpqK8Cert0109 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 256,
  edges := [(0, 6), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 3, 1, 2, 3, 0, 3, 3, 2, 2, 2, 1, 2, 3, 0, 2, 1, 3, 1, 2, 2, 3, 2, 0, 3, 1, 1, 2, 3, 2, 1, 3, 0, 2, 2, 1, 3, 2, 3, 1, 2, 0, 2, 1, 1, 2, 1, 1, 2, 2, 0, 1, 2, 1, 2, 2, 1, 1, 1, 0],
  parents := [0, 7, 6, 6, 2, 3, 0, 6, 6, 1, 4, 5, 7, 7, 7, 1, 6, 7, 2, 6, 2, 7, 2, 4, 6, 7, 6, 3, 7, 3, 3, 5, 6, 7, 4, 6, 4, 7, 2, 4, 6, 7, 6, 5, 7, 5, 3, 5, 6, 7, 6, 6, 2, 3, 6, 6, 6, 7, 4, 5, 7, 7, 7, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0109_valid : lpqSparseCertificateCheck lpqK8Cert0109 = true := by
  decide +kernel

theorem lpqK8Cert0109_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0109 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0109_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0109.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0109 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0109 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0109 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0109 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0109 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0109 lpqK8Cert0109_semantic_valid) s

theorem lpqK8Cert0109_real_primal_bound (x : Fin lpqK8Cert0109.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0109 x) :
    lpqSparsePrimalObjective lpqK8Cert0109 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0109 lpqK8Cert0109_valid x h

def lpqK8Cert0110 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 259,
  edges := [(0, 2), (1, 3), (2, 7), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 0, 1, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 1, 3, 4, 3, 3, 2, 4, 0, 3, 1, 4, 3, 3, 2, 1, 3, 0, 2, 3, 2, 2, 1, 3, 1, 2, 0, 3, 2, 2, 1, 4, 4, 3, 3, 0, 1, 1, 2, 3, 3, 2, 2, 1, 0, 2, 1, 3, 3, 2, 2, 1, 2, 0, 1, 2, 2, 1, 1, 2, 1, 1, 0],
  parents := [0, 3, 0, 7, 5, 7, 7, 2, 2, 1, 7, 1, 5, 7, 7, 3, 2, 3, 2, 7, 5, 7, 7, 2, 2, 3, 7, 3, 5, 7, 7, 3, 2, 3, 7, 7, 4, 4, 4, 5, 2, 3, 7, 7, 5, 5, 4, 5, 2, 3, 7, 7, 6, 4, 6, 6, 2, 3, 7, 7, 5, 7, 7, 7],
  demands := [(0, 1), (0, 4), (1, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0110_valid : lpqSparseCertificateCheck lpqK8Cert0110 = true := by
  decide +kernel

theorem lpqK8Cert0110_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0110 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0110_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0110.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0110 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0110 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0110 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0110 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0110 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0110 lpqK8Cert0110_semantic_valid) s

theorem lpqK8Cert0110_real_primal_bound (x : Fin lpqK8Cert0110.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0110 x) :
    lpqSparsePrimalObjective lpqK8Cert0110 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0110 lpqK8Cert0110_valid x h

def lpqK8Cert0111 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 260,
  edges := [(0, 2), (1, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 6, 1, 5, 3, 3, 2, 4, 6, 0, 5, 1, 3, 3, 4, 2, 1, 5, 0, 4, 2, 2, 1, 3, 5, 1, 4, 0, 2, 2, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 2, 2, 2, 0, 1, 1, 2, 4, 1, 3, 1, 1, 0, 2, 4, 2, 3, 1, 1, 1, 2, 0],
  parents := [0, 3, 0, 7, 6, 6, 2, 4, 2, 1, 6, 1, 7, 7, 4, 3, 2, 3, 2, 7, 6, 6, 2, 4, 2, 3, 6, 3, 7, 7, 4, 3, 2, 3, 6, 7, 4, 6, 4, 4, 2, 3, 6, 7, 6, 5, 5, 5, 2, 3, 6, 7, 6, 6, 6, 4, 2, 3, 6, 7, 7, 7, 4, 7],
  demands := [(0, 1), (0, 7), (1, 6), (2, 3)],
  weights := [49, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ))), (125, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0111_valid : lpqSparseCertificateCheck lpqK8Cert0111 = true := by
  decide +kernel

theorem lpqK8Cert0111_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0111 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0111_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0111.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0111 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0111 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0111 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0111 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0111 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0111 lpqK8Cert0111_semantic_valid) s

theorem lpqK8Cert0111_real_primal_bound (x : Fin lpqK8Cert0111.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0111 x) :
    lpqSparsePrimalObjective lpqK8Cert0111 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0111 lpqK8Cert0111_valid x h

def lpqK8Cert0112 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 261,
  edges := [(0, 2), (1, 5), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 1, 3, 3, 3, 4, 2, 4, 0, 3, 3, 3, 1, 2, 2, 1, 3, 0, 2, 2, 2, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 0, 1, 1, 4, 2, 3, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 5, 0, 7, 7, 7, 3, 2, 2, 1, 7, 6, 6, 1, 5, 5, 2, 5, 2, 7, 7, 7, 3, 2, 2, 5, 7, 3, 6, 6, 3, 3, 2, 5, 7, 6, 4, 6, 4, 4, 2, 5, 7, 6, 6, 5, 5, 5, 2, 5, 7, 6, 6, 6, 6, 3, 2, 5, 7, 7, 7, 7, 3, 7],
  demands := [(0, 1), (0, 6)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0112_valid : lpqSparseCertificateCheck lpqK8Cert0112 = true := by
  decide +kernel

theorem lpqK8Cert0112_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0112 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0112_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0112.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0112 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0112 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0112 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0112 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0112 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0112 lpqK8Cert0112_semantic_valid) s

theorem lpqK8Cert0112_real_primal_bound (x : Fin lpqK8Cert0112.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0112 x) :
    lpqSparsePrimalObjective lpqK8Cert0112 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0112 lpqK8Cert0112_valid x h

def lpqK8Cert0113 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 265,
  edges := [(0, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 1, 3, 2, 2, 4, 0, 3, 3, 3, 1, 2, 2, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 5, 6, 6, 0, 6, 4, 4, 4, 1, 6, 6, 6, 1, 5, 5, 4, 5, 2, 6, 6, 6, 2, 2, 4, 5, 6, 3, 6, 6, 3, 3, 4, 5, 6, 6, 4, 6, 4, 4, 4, 5, 6, 6, 6, 5, 5, 5, 4, 5, 6, 6, 6, 6, 6, 2, 4, 5, 7, 7, 7, 7, 2, 7],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0113_valid : lpqSparseCertificateCheck lpqK8Cert0113 = true := by
  decide +kernel

theorem lpqK8Cert0113_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0113 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0113_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0113.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0113 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0113 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0113 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0113 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0113 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0113 lpqK8Cert0113_semantic_valid) s

theorem lpqK8Cert0113_real_primal_bound (x : Fin lpqK8Cert0113.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0113 x) :
    lpqSparsePrimalObjective lpqK8Cert0113 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0113 lpqK8Cert0113_valid x h

def lpqK8Cert0114 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 268,
  edges := [(0, 6), (1, 7), (2, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 2, 3, 1, 2, 3, 0, 4, 3, 3, 2, 2, 1, 3, 4, 0, 1, 1, 2, 2, 3, 4, 3, 1, 0, 2, 1, 3, 2, 2, 3, 1, 2, 0, 3, 1, 2, 3, 2, 2, 1, 3, 0, 2, 1, 1, 2, 2, 3, 1, 2, 0, 1, 2, 1, 3, 2, 2, 1, 1, 0],
  parents := [0, 7, 4, 2, 6, 7, 0, 6, 6, 1, 3, 5, 6, 7, 7, 1, 6, 7, 2, 2, 2, 3, 4, 5, 6, 7, 3, 3, 2, 3, 4, 5, 6, 7, 4, 2, 4, 3, 4, 6, 6, 7, 3, 5, 2, 5, 7, 5, 6, 7, 4, 2, 6, 7, 6, 6, 6, 7, 3, 5, 6, 7, 7, 7],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0114_valid : lpqSparseCertificateCheck lpqK8Cert0114 = true := by
  decide +kernel

theorem lpqK8Cert0114_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0114 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0114_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0114.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0114 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0114 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0114 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0114 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0114 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0114 lpqK8Cert0114_semantic_valid) s

theorem lpqK8Cert0114_real_primal_bound (x : Fin lpqK8Cert0114.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0114 x) :
    lpqSparsePrimalObjective lpqK8Cert0114 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0114 lpqK8Cert0114_valid x h

def lpqK8Cert0115 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 269,
  edges := [(0, 5), (1, 7), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 1, 3, 2, 3, 0, 3, 2, 3, 2, 2, 1, 4, 3, 0, 1, 2, 3, 1, 2, 3, 2, 1, 0, 3, 2, 2, 1, 2, 3, 2, 3, 0, 1, 1, 2, 1, 2, 3, 2, 1, 0, 2, 1, 3, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 0],
  parents := [0, 7, 6, 7, 5, 0, 4, 5, 5, 1, 3, 7, 5, 7, 7, 1, 5, 7, 2, 2, 6, 7, 2, 3, 5, 7, 3, 3, 6, 7, 2, 3, 5, 7, 6, 7, 4, 4, 4, 5, 5, 7, 6, 7, 5, 5, 4, 5, 5, 7, 6, 2, 6, 4, 6, 6, 5, 7, 3, 7, 5, 7, 7, 7],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0115_valid : lpqSparseCertificateCheck lpqK8Cert0115 = true := by
  decide +kernel

theorem lpqK8Cert0115_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0115 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0115_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0115.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0115 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0115 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0115 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0115 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0115 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0115 lpqK8Cert0115_semantic_valid) s

theorem lpqK8Cert0115_real_primal_bound (x : Fin lpqK8Cert0115.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0115 x) :
    lpqSparsePrimalObjective lpqK8Cert0115 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0115 lpqK8Cert0115_valid x h

def lpqK8Cert0116 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 270,
  edges := [(0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 7, 1, 6, 2, 5, 3, 4, 7, 0, 6, 1, 5, 2, 4, 3, 1, 6, 0, 5, 1, 4, 2, 3, 6, 1, 5, 0, 4, 1, 3, 2, 2, 5, 1, 4, 0, 3, 1, 2, 5, 2, 4, 1, 3, 0, 2, 1, 3, 4, 2, 3, 1, 2, 0, 1, 4, 3, 3, 2, 2, 1, 1, 0],
  parents := [0, 3, 0, 5, 2, 7, 4, 6, 2, 1, 4, 1, 6, 3, 7, 5, 2, 3, 2, 5, 2, 7, 4, 6, 2, 3, 4, 3, 6, 3, 7, 5, 2, 3, 4, 5, 4, 7, 4, 6, 2, 3, 4, 5, 6, 5, 7, 5, 2, 3, 4, 5, 6, 7, 6, 6, 2, 3, 4, 5, 6, 7, 7, 7],
  demands := [(0, 3), (0, 7), (1, 2), (1, 6), (2, 5), (3, 4)],
  weights := [49, 25, 49, 25, 25, 25],
  dualCuts := [(85, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0116_valid : lpqSparseCertificateCheck lpqK8Cert0116 = true := by
  decide +kernel

theorem lpqK8Cert0116_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0116 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0116_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0116.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0116 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0116 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0116 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0116 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0116 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0116 lpqK8Cert0116_semantic_valid) s

theorem lpqK8Cert0116_real_primal_bound (x : Fin lpqK8Cert0116.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0116 x) :
    lpqSparsePrimalObjective lpqK8Cert0116 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0116 lpqK8Cert0116_valid x h

def lpqK8Cert0117 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 271,
  edges := [(0, 2), (1, 6), (2, 3), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 5, 1, 2, 5, 4, 4, 3, 5, 0, 4, 3, 2, 3, 1, 2, 1, 4, 0, 1, 4, 3, 3, 2, 2, 3, 1, 0, 3, 2, 2, 1, 5, 2, 4, 3, 0, 1, 1, 2, 4, 3, 3, 2, 1, 0, 2, 1, 4, 1, 3, 2, 1, 2, 0, 1, 3, 2, 2, 1, 2, 1, 1, 0],
  parents := [0, 6, 0, 2, 5, 7, 7, 3, 2, 1, 3, 7, 6, 4, 1, 6, 2, 6, 2, 2, 5, 7, 7, 3, 2, 6, 3, 3, 5, 7, 7, 3, 2, 6, 3, 7, 4, 4, 4, 5, 2, 6, 3, 7, 5, 5, 4, 5, 2, 6, 3, 7, 6, 4, 6, 6, 2, 6, 3, 7, 5, 7, 7, 7],
  demands := [(0, 5), (0, 6), (1, 2), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(121, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0117_valid : lpqSparseCertificateCheck lpqK8Cert0117 = true := by
  decide +kernel

theorem lpqK8Cert0117_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0117 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0117_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0117.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0117 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0117 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0117 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0117 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0117 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0117 lpqK8Cert0117_semantic_valid) s

theorem lpqK8Cert0117_real_primal_bound (x : Fin lpqK8Cert0117.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0117 x) :
    lpqSparsePrimalObjective lpqK8Cert0117 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0117 lpqK8Cert0117_valid x h

def lpqK8Cert0118 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 277,
  edges := [(0, 6), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 3, 1, 2, 3, 0, 3, 2, 3, 2, 2, 1, 2, 3, 0, 3, 2, 1, 1, 2, 3, 2, 3, 0, 1, 2, 2, 1, 2, 3, 2, 1, 0, 1, 1, 2, 3, 2, 1, 2, 1, 0, 2, 1, 1, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 0],
  parents := [0, 7, 6, 4, 6, 2, 0, 6, 6, 1, 5, 7, 3, 7, 7, 1, 6, 7, 2, 4, 5, 2, 2, 5, 6, 7, 5, 3, 3, 4, 4, 3, 6, 7, 5, 4, 4, 4, 4, 3, 6, 7, 5, 4, 5, 5, 2, 5, 6, 7, 6, 4, 6, 2, 6, 6, 6, 7, 5, 7, 3, 7, 7, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0118_valid : lpqSparseCertificateCheck lpqK8Cert0118 = true := by
  decide +kernel

theorem lpqK8Cert0118_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0118 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0118_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0118.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0118 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0118 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0118 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0118 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0118 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0118 lpqK8Cert0118_semantic_valid) s

theorem lpqK8Cert0118_real_primal_bound (x : Fin lpqK8Cert0118.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0118 x) :
    lpqSparsePrimalObjective lpqK8Cert0118 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0118 lpqK8Cert0118_valid x h

def lpqK8Cert0119 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 278,
  edges := [(0, 4), (1, 5), (2, 4), (2, 7), (3, 5), (3, 6), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 3, 1, 4, 2, 3, 5, 0, 3, 2, 4, 1, 3, 2, 2, 3, 0, 3, 1, 2, 2, 1, 3, 2, 3, 0, 2, 1, 1, 2, 1, 4, 1, 2, 0, 3, 1, 2, 4, 1, 2, 1, 3, 0, 2, 1, 2, 3, 2, 1, 1, 2, 0, 1, 3, 2, 1, 2, 2, 1, 1, 0],
  parents := [0, 5, 4, 6, 0, 7, 4, 2, 4, 1, 7, 5, 6, 1, 3, 5, 4, 5, 2, 6, 2, 7, 4, 2, 4, 5, 7, 3, 6, 3, 3, 5, 4, 5, 4, 6, 4, 7, 4, 2, 4, 5, 7, 5, 6, 5, 3, 5, 4, 5, 4, 6, 6, 3, 6, 6, 4, 5, 7, 5, 2, 7, 7, 7],
  demands := [(0, 5), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0119_valid : lpqSparseCertificateCheck lpqK8Cert0119 = true := by
  decide +kernel

theorem lpqK8Cert0119_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0119 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0119_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0119.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0119 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0119 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0119 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0119 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0119 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0119 lpqK8Cert0119_semantic_valid) s

theorem lpqK8Cert0119_real_primal_bound (x : Fin lpqK8Cert0119.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0119 x) :
    lpqSparsePrimalObjective lpqK8Cert0119 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0119 lpqK8Cert0119_valid x h

def lpqK8Cert0120 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 284,
  edges := [(0, 2), (1, 6), (2, 6), (3, 4), (3, 5), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 1, 5, 4, 4, 2, 3, 3, 0, 2, 4, 3, 3, 1, 2, 1, 2, 0, 4, 3, 3, 1, 2, 5, 4, 4, 0, 1, 1, 3, 2, 4, 3, 3, 1, 0, 2, 2, 1, 4, 3, 3, 1, 2, 0, 2, 1, 2, 1, 1, 3, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 0],
  parents := [0, 6, 0, 4, 7, 7, 2, 6, 2, 1, 6, 4, 7, 7, 1, 6, 2, 6, 2, 4, 7, 7, 2, 6, 2, 6, 6, 3, 3, 3, 7, 4, 2, 6, 6, 4, 4, 3, 7, 4, 2, 6, 6, 5, 3, 5, 7, 5, 2, 6, 6, 4, 7, 7, 6, 6, 2, 6, 6, 4, 7, 7, 7, 7],
  demands := [(0, 4), (0, 5), (1, 3), (2, 3)],
  weights := [25, 25, 25, 25],
  dualCuts := [(92, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0120_valid : lpqSparseCertificateCheck lpqK8Cert0120 = true := by
  decide +kernel

theorem lpqK8Cert0120_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0120 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0120_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0120.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0120 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0120 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0120 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0120 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0120 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0120 lpqK8Cert0120_semantic_valid) s

theorem lpqK8Cert0120_real_primal_bound (x : Fin lpqK8Cert0120.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0120 x) :
    lpqSparsePrimalObjective lpqK8Cert0120 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0120 lpqK8Cert0120_valid x h

def lpqK8Cert0121 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 285,
  edges := [(0, 1), (1, 2), (2, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 1, 2, 6, 3, 5, 5, 4, 1, 0, 1, 5, 2, 4, 4, 3, 2, 1, 0, 4, 1, 3, 3, 2, 6, 5, 4, 0, 3, 1, 1, 2, 3, 2, 1, 3, 0, 2, 2, 1, 5, 4, 3, 1, 2, 0, 2, 1, 5, 4, 3, 1, 2, 2, 0, 1, 4, 3, 2, 2, 1, 1, 1, 0],
  parents := [0, 0, 1, 5, 2, 7, 7, 4, 1, 1, 1, 5, 2, 7, 7, 4, 1, 2, 2, 5, 2, 7, 7, 4, 1, 2, 4, 3, 7, 3, 3, 5, 1, 2, 4, 5, 4, 7, 7, 4, 1, 2, 4, 5, 7, 5, 3, 5, 1, 2, 4, 6, 7, 3, 6, 6, 1, 2, 4, 5, 7, 7, 7, 7],
  demands := [(0, 3), (0, 7), (1, 5), (1, 6), (2, 3)],
  weights := [49, 25, 25, 25, 25],
  dualCuts := [(116, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0121_valid : lpqSparseCertificateCheck lpqK8Cert0121 = true := by
  decide +kernel

theorem lpqK8Cert0121_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0121 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0121_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0121.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0121 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0121 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0121 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0121 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0121 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0121 lpqK8Cert0121_semantic_valid) s

theorem lpqK8Cert0121_real_primal_bound (x : Fin lpqK8Cert0121.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0121 x) :
    lpqSparsePrimalObjective lpqK8Cert0121 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0121 lpqK8Cert0121_valid x h

def lpqK8Cert0122 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 286,
  edges := [(0, 6), (1, 3), (1, 4), (2, 5), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 3, 3, 1, 2, 4, 0, 4, 1, 1, 3, 3, 2, 2, 4, 0, 3, 3, 1, 1, 2, 3, 1, 3, 0, 2, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 0],
  parents := [0, 3, 6, 7, 7, 2, 0, 6, 6, 1, 5, 1, 1, 7, 7, 3, 6, 3, 2, 7, 7, 2, 2, 5, 6, 3, 5, 3, 1, 7, 7, 3, 6, 4, 5, 1, 4, 7, 7, 4, 6, 3, 5, 7, 7, 5, 2, 5, 6, 3, 6, 7, 7, 2, 6, 6, 6, 3, 5, 7, 7, 7, 7, 7],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0122_valid : lpqSparseCertificateCheck lpqK8Cert0122 = true := by
  decide +kernel

theorem lpqK8Cert0122_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0122 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0122_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0122.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0122 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0122 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0122 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0122 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0122 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0122 lpqK8Cert0122_semantic_valid) s

theorem lpqK8Cert0122_real_primal_bound (x : Fin lpqK8Cert0122.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0122 x) :
    lpqSparsePrimalObjective lpqK8Cert0122 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0122 lpqK8Cert0122_valid x h

def lpqK8Cert0123 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 291,
  edges := [(0, 4), (1, 4), (1, 6), (2, 5), (2, 7), (3, 5), (3, 7), (4, 7), (5, 6), (6, 7)],
  sideColors := [0, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 1, 4, 3, 2, 2, 0, 3, 3, 1, 2, 1, 2, 3, 3, 0, 2, 2, 1, 2, 1, 3, 3, 2, 0, 2, 1, 2, 1, 1, 1, 2, 2, 0, 3, 2, 1, 4, 2, 1, 1, 3, 0, 1, 2, 3, 1, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 2, 1, 0],
  parents := [0, 4, 7, 7, 0, 6, 1, 4, 4, 1, 7, 7, 1, 6, 1, 4, 4, 6, 2, 5, 7, 2, 5, 2, 4, 6, 5, 3, 7, 3, 5, 3, 4, 4, 7, 7, 4, 6, 1, 4, 4, 6, 5, 5, 7, 5, 5, 2, 4, 6, 5, 5, 1, 6, 6, 6, 4, 4, 7, 7, 7, 2, 7, 7],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0123_valid : lpqSparseCertificateCheck lpqK8Cert0123 = true := by
  decide +kernel

theorem lpqK8Cert0123_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0123 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0123_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0123.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0123 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0123 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0123 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0123 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0123 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0123 lpqK8Cert0123_semantic_valid) s

theorem lpqK8Cert0123_real_primal_bound (x : Fin lpqK8Cert0123.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0123 x) :
    lpqSparsePrimalObjective lpqK8Cert0123 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0123 lpqK8Cert0123_valid x h

def lpqK8Cert0124 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 292,
  edges := [(0, 5), (1, 2), (1, 5), (2, 6), (3, 6), (3, 7), (4, 6), (4, 7), (5, 7)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 1, 4, 2, 2, 0, 1, 3, 3, 1, 2, 2, 3, 1, 0, 2, 2, 2, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 0, 3, 1, 4, 2, 1, 1, 1, 3, 0, 2, 2, 2, 3, 1, 1, 1, 2, 0],
  parents := [0, 5, 1, 7, 7, 0, 2, 5, 5, 1, 1, 6, 6, 1, 2, 5, 5, 2, 2, 6, 6, 1, 2, 5, 5, 2, 6, 3, 6, 7, 3, 3, 5, 2, 6, 6, 4, 7, 4, 4, 5, 5, 1, 7, 7, 5, 2, 5, 5, 2, 6, 6, 6, 1, 6, 3, 5, 5, 6, 7, 7, 7, 3, 7],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0124_valid : lpqSparseCertificateCheck lpqK8Cert0124 = true := by
  decide +kernel

theorem lpqK8Cert0124_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0124 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0124_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0124.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0124 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0124 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0124 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0124 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0124 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0124 lpqK8Cert0124_semantic_valid) s

theorem lpqK8Cert0124_real_primal_bound (x : Fin lpqK8Cert0124.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0124 x) :
    lpqSparsePrimalObjective lpqK8Cert0124 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0124 lpqK8Cert0124_valid x h

def lpqK8Cert0125 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 293,
  edges := [(0, 1), (1, 2), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 5, 5, 4, 4, 3, 1, 0, 1, 4, 4, 3, 3, 2, 2, 1, 0, 3, 3, 2, 2, 1, 5, 4, 3, 0, 2, 1, 1, 2, 5, 4, 3, 2, 0, 1, 1, 2, 4, 3, 2, 1, 1, 0, 2, 1, 4, 3, 2, 1, 1, 2, 0, 1, 3, 2, 1, 2, 2, 1, 1, 0],
  parents := [0, 0, 1, 5, 5, 7, 7, 2, 1, 1, 1, 5, 5, 7, 7, 2, 1, 2, 2, 5, 5, 7, 7, 2, 1, 2, 7, 3, 5, 3, 3, 5, 1, 2, 7, 5, 4, 4, 4, 5, 1, 2, 7, 5, 5, 5, 3, 5, 1, 2, 7, 6, 6, 3, 6, 6, 1, 2, 7, 5, 5, 7, 7, 7],
  demands := [(0, 5), (0, 6), (1, 3), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(124, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0125_valid : lpqSparseCertificateCheck lpqK8Cert0125 = true := by
  decide +kernel

theorem lpqK8Cert0125_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0125 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0125_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0125.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0125 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0125 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0125 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0125 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0125 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0125 lpqK8Cert0125_semantic_valid) s

theorem lpqK8Cert0125_real_primal_bound (x : Fin lpqK8Cert0125.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0125 x) :
    lpqSparsePrimalObjective lpqK8Cert0125 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0125 lpqK8Cert0125_valid x h

def lpqK8Cert0126 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 299,
  edges := [(0, 5), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 1, 1, 2, 2, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 5, 6, 6, 1, 0, 5, 5, 5, 1, 6, 6, 1, 1, 4, 4, 5, 4, 2, 6, 6, 6, 2, 2, 5, 4, 6, 3, 6, 6, 3, 3, 5, 4, 6, 6, 4, 1, 4, 4, 5, 5, 6, 6, 1, 5, 5, 5, 5, 4, 6, 6, 6, 6, 6, 2, 5, 4, 7, 7, 7, 7, 2, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0126_valid : lpqSparseCertificateCheck lpqK8Cert0126 = true := by
  decide +kernel

theorem lpqK8Cert0126_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0126 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0126_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0126.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0126 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0126 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0126 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0126 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0126 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0126 lpqK8Cert0126_semantic_valid) s

theorem lpqK8Cert0126_real_primal_bound (x : Fin lpqK8Cert0126.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0126 x) :
    lpqSparsePrimalObjective lpqK8Cert0126 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0126 lpqK8Cert0126_valid x h

def lpqK8Cert0127 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 300,
  edges := [(0, 6), (1, 2), (1, 6), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  sideColors := [0, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 2, 1, 2, 2, 0, 1, 3, 3, 2, 1, 2, 3, 1, 0, 2, 2, 3, 2, 1, 3, 3, 2, 0, 2, 1, 2, 1, 3, 3, 2, 2, 0, 1, 2, 1, 2, 2, 3, 1, 1, 0, 1, 2, 1, 1, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 2, 1, 0],
  parents := [0, 6, 1, 5, 5, 6, 0, 6, 6, 1, 1, 7, 7, 6, 1, 2, 6, 2, 2, 7, 7, 6, 1, 2, 6, 6, 7, 3, 5, 3, 5, 3, 6, 6, 7, 5, 4, 4, 5, 4, 6, 6, 7, 5, 5, 5, 5, 3, 6, 6, 1, 5, 5, 6, 6, 6, 6, 2, 7, 7, 7, 3, 7, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0127_valid : lpqSparseCertificateCheck lpqK8Cert0127 = true := by
  decide +kernel

theorem lpqK8Cert0127_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0127 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0127_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0127.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0127 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0127 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0127 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0127 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0127 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0127 lpqK8Cert0127_semantic_valid) s

theorem lpqK8Cert0127_real_primal_bound (x : Fin lpqK8Cert0127.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0127 x) :
    lpqSparsePrimalObjective lpqK8Cert0127 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0127 lpqK8Cert0127_valid x h

def lpqK8Cert0128 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 306,
  edges := [(0, 2), (1, 7), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 4, 4, 3, 3, 2, 3, 0, 2, 3, 3, 2, 2, 1, 1, 2, 0, 3, 3, 2, 2, 1, 4, 3, 3, 0, 2, 1, 1, 2, 4, 3, 3, 2, 0, 1, 1, 2, 3, 2, 2, 1, 1, 0, 2, 1, 3, 2, 2, 1, 1, 2, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0],
  parents := [0, 7, 0, 5, 5, 7, 7, 2, 2, 1, 7, 5, 5, 7, 7, 1, 2, 7, 2, 5, 5, 7, 7, 2, 2, 7, 7, 3, 5, 3, 3, 5, 2, 7, 7, 5, 4, 4, 4, 5, 2, 7, 7, 5, 5, 5, 3, 5, 2, 7, 7, 6, 6, 3, 6, 6, 2, 7, 7, 5, 5, 7, 7, 7],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0128_valid : lpqSparseCertificateCheck lpqK8Cert0128 = true := by
  decide +kernel

theorem lpqK8Cert0128_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0128 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0128_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0128.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0128 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0128 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0128 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0128 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0128 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0128 lpqK8Cert0128_semantic_valid) s

theorem lpqK8Cert0128_real_primal_bound (x : Fin lpqK8Cert0128.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0128 x) :
    lpqSparsePrimalObjective lpqK8Cert0128 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0128 lpqK8Cert0128_valid x h

def lpqK8Cert0129 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 314,
  edges := [(0, 3), (1, 7), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 1, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 4, 1, 3, 3, 2, 2, 3, 0, 3, 2, 2, 2, 3, 1, 4, 3, 0, 3, 1, 1, 2, 2, 1, 2, 3, 0, 2, 2, 1, 1, 3, 2, 1, 2, 0, 2, 1, 1, 3, 2, 1, 2, 2, 0, 1, 1, 2, 3, 2, 1, 1, 1, 0, 2, 2, 1, 2, 1, 1, 1, 2, 0],
  parents := [0, 7, 4, 0, 6, 6, 3, 3, 3, 1, 4, 7, 7, 7, 3, 1, 3, 7, 2, 6, 2, 2, 4, 4, 3, 7, 4, 3, 6, 6, 3, 3, 3, 7, 4, 6, 4, 2, 4, 4, 3, 7, 5, 6, 2, 5, 5, 5, 3, 7, 4, 6, 6, 6, 6, 3, 3, 7, 4, 7, 7, 7, 3, 7],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0129_valid : lpqSparseCertificateCheck lpqK8Cert0129 = true := by
  decide +kernel

theorem lpqK8Cert0129_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0129 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0129_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0129.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0129 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0129 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0129 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0129 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0129 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0129 lpqK8Cert0129_semantic_valid) s

theorem lpqK8Cert0129_real_primal_bound (x : Fin lpqK8Cert0129.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0129 x) :
    lpqSparsePrimalObjective lpqK8Cert0129 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0129 lpqK8Cert0129_valid x h

def lpqK8Cert0130 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 315,
  edges := [(0, 4), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 1, 2, 2, 3, 3, 0, 4, 3, 2, 1, 3, 2, 3, 4, 0, 1, 2, 3, 1, 2, 4, 3, 1, 0, 3, 2, 2, 1, 1, 2, 2, 3, 0, 1, 1, 2, 2, 1, 3, 2, 1, 0, 2, 1, 2, 3, 1, 2, 1, 2, 0, 1, 3, 2, 2, 1, 2, 1, 1, 0],
  parents := [0, 5, 6, 7, 0, 4, 4, 5, 4, 1, 6, 7, 5, 1, 4, 5, 4, 5, 2, 2, 6, 7, 2, 3, 4, 5, 3, 3, 6, 7, 2, 3, 4, 5, 6, 7, 4, 4, 4, 5, 4, 5, 6, 7, 5, 5, 4, 5, 4, 5, 6, 2, 6, 4, 6, 6, 4, 5, 3, 7, 5, 7, 7, 7],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0130_valid : lpqSparseCertificateCheck lpqK8Cert0130 = true := by
  decide +kernel

theorem lpqK8Cert0130_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0130 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0130_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0130.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0130 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0130 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0130 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0130 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0130 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0130 lpqK8Cert0130_semantic_valid) s

theorem lpqK8Cert0130_real_primal_bound (x : Fin lpqK8Cert0130.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0130 x) :
    lpqSparsePrimalObjective lpqK8Cert0130 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0130 lpqK8Cert0130_valid x h

def lpqK8Cert0131 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 316,
  edges := [(0, 2), (1, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 1, 4, 4, 2, 3, 3, 5, 0, 4, 3, 1, 3, 2, 2, 1, 4, 0, 3, 3, 1, 2, 2, 4, 3, 3, 0, 2, 2, 1, 1, 4, 1, 3, 2, 0, 2, 1, 1, 2, 3, 1, 2, 2, 0, 1, 1, 3, 2, 2, 1, 1, 1, 0, 2, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 4, 0, 6, 6, 2, 5, 5, 2, 1, 5, 6, 1, 6, 4, 4, 2, 4, 2, 6, 6, 2, 5, 5, 2, 4, 5, 3, 6, 6, 3, 3, 2, 4, 5, 6, 4, 6, 4, 4, 2, 4, 5, 6, 6, 5, 5, 5, 2, 4, 5, 6, 6, 6, 6, 3, 2, 4, 5, 7, 7, 7, 3, 7],
  demands := [(0, 3), (0, 4), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(125, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0131_valid : lpqSparseCertificateCheck lpqK8Cert0131 = true := by
  decide +kernel

theorem lpqK8Cert0131_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0131 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0131_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0131.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0131 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0131 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0131 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0131 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0131 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0131 lpqK8Cert0131_semantic_valid) s

theorem lpqK8Cert0131_real_primal_bound (x : Fin lpqK8Cert0131.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0131 x) :
    lpqSparsePrimalObjective lpqK8Cert0131 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0131 lpqK8Cert0131_valid x h

def lpqK8Cert0132 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 317,
  edges := [(0, 2), (1, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 5, 1, 4, 3, 4, 2, 3, 5, 0, 4, 1, 4, 3, 3, 2, 1, 4, 0, 3, 2, 3, 1, 2, 4, 1, 3, 0, 3, 2, 2, 1, 3, 4, 2, 3, 0, 1, 1, 2, 4, 3, 3, 2, 1, 0, 2, 1, 2, 3, 1, 2, 1, 2, 0, 1, 3, 2, 2, 1, 2, 1, 1, 0],
  parents := [0, 3, 0, 7, 6, 4, 2, 6, 2, 1, 6, 1, 5, 7, 7, 3, 2, 3, 2, 7, 6, 4, 2, 6, 2, 3, 6, 3, 5, 7, 7, 3, 2, 3, 6, 7, 4, 4, 4, 5, 2, 3, 6, 7, 5, 5, 4, 5, 2, 3, 6, 7, 6, 4, 6, 6, 2, 3, 6, 7, 5, 7, 7, 7],
  demands := [(0, 3), (0, 5), (1, 2), (1, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(125, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0132_valid : lpqSparseCertificateCheck lpqK8Cert0132 = true := by
  decide +kernel

theorem lpqK8Cert0132_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0132 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0132_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0132.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0132 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0132 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0132 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0132 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0132 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0132 lpqK8Cert0132_semantic_valid) s

theorem lpqK8Cert0132_real_primal_bound (x : Fin lpqK8Cert0132.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0132 x) :
    lpqSparsePrimalObjective lpqK8Cert0132 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0132 lpqK8Cert0132_valid x h

def lpqK8Cert0133 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 321,
  edges := [(0, 1), (1, 7), (2, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 1, 5, 4, 4, 3, 3, 2, 1, 0, 4, 3, 3, 2, 2, 1, 5, 4, 0, 1, 1, 2, 2, 3, 4, 3, 1, 0, 2, 1, 3, 2, 4, 3, 1, 2, 0, 3, 1, 2, 3, 2, 2, 1, 3, 0, 2, 1, 3, 2, 2, 3, 1, 2, 0, 1, 2, 1, 3, 2, 2, 1, 1, 0],
  parents := [0, 0, 3, 5, 6, 7, 7, 1, 1, 1, 3, 5, 6, 7, 7, 1, 1, 7, 2, 2, 2, 3, 4, 5, 1, 7, 3, 3, 2, 3, 4, 5, 1, 7, 4, 2, 4, 3, 4, 6, 1, 7, 3, 5, 2, 5, 7, 5, 1, 7, 4, 2, 6, 7, 6, 6, 1, 7, 3, 5, 6, 7, 7, 7],
  demands := [(0, 3), (0, 4), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(126, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0133_valid : lpqSparseCertificateCheck lpqK8Cert0133 = true := by
  decide +kernel

theorem lpqK8Cert0133_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0133 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0133_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0133.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0133 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0133 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0133 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0133 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0133 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0133 lpqK8Cert0133_semantic_valid) s

theorem lpqK8Cert0133_real_primal_bound (x : Fin lpqK8Cert0133.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0133 x) :
    lpqSparsePrimalObjective lpqK8Cert0133 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0133 lpqK8Cert0133_valid x h

def lpqK8Cert0134 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 323,
  edges := [(0, 1), (1, 7), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 1, 4, 4, 3, 3, 3, 2, 1, 0, 3, 3, 2, 2, 2, 1, 4, 3, 0, 2, 1, 3, 1, 2, 4, 3, 2, 0, 3, 1, 1, 2, 3, 2, 1, 3, 0, 2, 2, 1, 3, 2, 3, 1, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 0, 1, 2, 1, 2, 2, 1, 1, 1, 0],
  parents := [0, 0, 4, 5, 7, 7, 7, 1, 1, 1, 4, 5, 7, 7, 7, 1, 1, 7, 2, 6, 2, 7, 2, 4, 1, 7, 6, 3, 7, 3, 3, 5, 1, 7, 4, 6, 4, 7, 2, 4, 1, 7, 6, 5, 7, 5, 3, 5, 1, 7, 6, 6, 2, 3, 6, 6, 1, 7, 4, 5, 7, 7, 7, 7],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0134_valid : lpqSparseCertificateCheck lpqK8Cert0134 = true := by
  decide +kernel

theorem lpqK8Cert0134_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0134 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0134_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0134.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0134 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0134 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0134 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0134 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0134 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0134 lpqK8Cert0134_semantic_valid) s

theorem lpqK8Cert0134_real_primal_bound (x : Fin lpqK8Cert0134.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0134 x) :
    lpqSparsePrimalObjective lpqK8Cert0134 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0134 lpqK8Cert0134_valid x h

def lpqK8Cert0135 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 324,
  edges := [(0, 4), (1, 2), (1, 6), (2, 7), (3, 5), (3, 7), (4, 5), (4, 7), (5, 6), (6, 7)],
  sideColors := [0, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 1, 2, 3, 2, 4, 0, 1, 3, 3, 2, 1, 2, 3, 1, 0, 2, 2, 3, 2, 1, 3, 3, 2, 0, 2, 1, 2, 1, 1, 3, 2, 2, 0, 1, 2, 1, 2, 2, 3, 1, 1, 0, 1, 2, 3, 1, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 2, 1, 0],
  parents := [0, 6, 7, 5, 0, 4, 5, 4, 4, 1, 1, 7, 7, 6, 1, 2, 4, 2, 2, 7, 7, 6, 1, 2, 4, 6, 7, 3, 5, 3, 5, 3, 4, 6, 7, 5, 4, 4, 5, 4, 4, 6, 7, 5, 5, 5, 5, 3, 4, 6, 1, 5, 5, 6, 6, 6, 4, 2, 7, 7, 7, 3, 7, 7],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0135_valid : lpqSparseCertificateCheck lpqK8Cert0135 = true := by
  decide +kernel

theorem lpqK8Cert0135_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0135 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0135_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0135.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0135 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0135 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0135 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0135 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0135 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0135 lpqK8Cert0135_semantic_valid) s

theorem lpqK8Cert0135_real_primal_bound (x : Fin lpqK8Cert0135.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0135 x) :
    lpqSparsePrimalObjective lpqK8Cert0135 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0135 lpqK8Cert0135_valid x h

def lpqK8Cert0136 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 325,
  edges := [(0, 5), (1, 2), (1, 3), (2, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 3, 3, 1, 2, 2, 4, 0, 1, 1, 3, 3, 2, 2, 3, 1, 0, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 2, 2, 2, 0, 1, 1, 2, 2, 1, 3, 1, 1, 0, 2, 2, 2, 3, 1, 1, 1, 2, 0],
  parents := [0, 2, 6, 7, 6, 0, 5, 5, 5, 1, 1, 1, 6, 6, 2, 3, 5, 2, 2, 1, 6, 6, 2, 3, 5, 3, 1, 3, 7, 7, 2, 3, 5, 2, 6, 7, 4, 6, 4, 4, 5, 2, 6, 7, 6, 5, 5, 5, 5, 2, 6, 1, 6, 6, 6, 4, 5, 3, 1, 7, 7, 7, 4, 7],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0136_valid : lpqSparseCertificateCheck lpqK8Cert0136 = true := by
  decide +kernel

theorem lpqK8Cert0136_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0136 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0136_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0136.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0136 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0136 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0136 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0136 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0136 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0136 lpqK8Cert0136_semantic_valid) s

theorem lpqK8Cert0136_real_primal_bound (x : Fin lpqK8Cert0136.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0136 x) :
    lpqSparsePrimalObjective lpqK8Cert0136 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0136 lpqK8Cert0136_valid x h

def lpqK8Cert0137 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 326,
  edges := [(0, 1), (1, 5), (2, 3), (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 1, 5, 4, 3, 2, 4, 3, 1, 0, 4, 3, 2, 1, 3, 2, 5, 4, 0, 1, 2, 3, 1, 2, 4, 3, 1, 0, 3, 2, 2, 1, 3, 2, 2, 3, 0, 1, 1, 2, 2, 1, 3, 2, 1, 0, 2, 1, 4, 3, 1, 2, 1, 2, 0, 1, 3, 2, 2, 1, 2, 1, 1, 0],
  parents := [0, 0, 6, 7, 5, 1, 4, 5, 1, 1, 6, 7, 5, 1, 4, 5, 1, 5, 2, 2, 6, 7, 2, 3, 1, 5, 3, 3, 6, 7, 2, 3, 1, 5, 6, 7, 4, 4, 4, 5, 1, 5, 6, 7, 5, 5, 4, 5, 1, 5, 6, 2, 6, 4, 6, 6, 1, 5, 3, 7, 5, 7, 7, 7],
  demands := [(0, 3), (0, 6), (1, 2)],
  weights := [25, 25, 25],
  dualCuts := [(126, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0137_valid : lpqSparseCertificateCheck lpqK8Cert0137 = true := by
  decide +kernel

theorem lpqK8Cert0137_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0137 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0137_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0137.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0137 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0137 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0137 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0137 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0137 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0137 lpqK8Cert0137_semantic_valid) s

theorem lpqK8Cert0137_real_primal_bound (x : Fin lpqK8Cert0137.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0137 x) :
    lpqSparsePrimalObjective lpqK8Cert0137 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0137 lpqK8Cert0137_valid x h

def lpqK8Cert0138 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 331,
  edges := [(0, 1), (1, 7), (2, 5), (2, 6), (3, 4), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 1, 4, 3, 4, 3, 3, 2, 1, 0, 3, 2, 3, 2, 2, 1, 4, 3, 0, 3, 2, 1, 1, 2, 3, 2, 3, 0, 1, 2, 2, 1, 4, 3, 2, 1, 0, 1, 1, 2, 3, 2, 1, 2, 1, 0, 2, 1, 3, 2, 1, 2, 1, 2, 0, 1, 2, 1, 2, 1, 2, 1, 1, 0],
  parents := [0, 0, 5, 7, 3, 7, 7, 1, 1, 1, 5, 7, 3, 7, 7, 1, 1, 7, 2, 4, 5, 2, 2, 5, 1, 7, 5, 3, 3, 4, 4, 3, 1, 7, 5, 4, 4, 4, 4, 3, 1, 7, 5, 4, 5, 5, 2, 5, 1, 7, 6, 4, 6, 2, 6, 6, 1, 7, 5, 7, 3, 7, 7, 7],
  demands := [(0, 2), (0, 4)],
  weights := [25, 25],
  dualCuts := [(127, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0138_valid : lpqSparseCertificateCheck lpqK8Cert0138 = true := by
  decide +kernel

theorem lpqK8Cert0138_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0138 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0138_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0138.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0138 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0138 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0138 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0138 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0138 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0138 lpqK8Cert0138_semantic_valid) s

theorem lpqK8Cert0138_real_primal_bound (x : Fin lpqK8Cert0138.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0138 x) :
    lpqSparsePrimalObjective lpqK8Cert0138 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0138 lpqK8Cert0138_valid x h

def lpqK8Cert0139 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 332,
  edges := [(0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 3, 3, 2, 2, 4, 0, 3, 3, 1, 1, 2, 2, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 4, 6, 0, 6, 6, 3, 3, 3, 1, 6, 6, 1, 1, 4, 4, 3, 4, 2, 6, 6, 6, 2, 2, 3, 4, 6, 3, 6, 6, 3, 3, 3, 4, 6, 6, 4, 1, 4, 4, 3, 5, 6, 6, 1, 5, 5, 5, 3, 4, 6, 6, 6, 6, 6, 2, 3, 4, 7, 7, 7, 7, 2, 7],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0139_valid : lpqSparseCertificateCheck lpqK8Cert0139 = true := by
  decide +kernel

theorem lpqK8Cert0139_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0139 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0139_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0139.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0139 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0139 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0139 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0139 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0139 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0139 lpqK8Cert0139_semantic_valid) s

theorem lpqK8Cert0139_real_primal_bound (x : Fin lpqK8Cert0139.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0139 x) :
    lpqSparsePrimalObjective lpqK8Cert0139 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0139 lpqK8Cert0139_valid x h

def lpqK8Cert0140 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 334,
  edges := [(0, 6), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 3, 1, 2, 3, 0, 3, 3, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 1, 2, 2, 3, 2, 0, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 1, 1, 2, 1, 1, 2, 2, 0, 1, 2, 1, 2, 2, 1, 1, 1, 0],
  parents := [0, 7, 6, 6, 2, 2, 0, 6, 6, 1, 4, 4, 7, 7, 7, 1, 6, 7, 2, 4, 2, 2, 2, 4, 6, 7, 4, 3, 3, 3, 3, 4, 6, 7, 4, 4, 4, 2, 2, 4, 6, 7, 5, 5, 2, 5, 2, 5, 6, 7, 6, 6, 2, 2, 6, 6, 6, 7, 4, 4, 7, 7, 7, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0140_valid : lpqSparseCertificateCheck lpqK8Cert0140 = true := by
  decide +kernel

theorem lpqK8Cert0140_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0140 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0140_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0140.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0140 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0140 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0140 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0140 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0140 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0140 lpqK8Cert0140_semantic_valid) s

theorem lpqK8Cert0140_real_primal_bound (x : Fin lpqK8Cert0140.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0140 x) :
    lpqSparsePrimalObjective lpqK8Cert0140 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0140 lpqK8Cert0140_valid x h

def lpqK8Cert0141 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 335,
  edges := [(0, 2), (1, 3), (2, 4), (2, 5), (3, 6), (3, 7), (4, 6), (4, 7), (5, 6), (5, 7)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 1, 4, 2, 2, 3, 3, 5, 0, 4, 1, 3, 3, 2, 2, 1, 4, 0, 3, 1, 1, 2, 2, 4, 1, 3, 0, 2, 2, 1, 1, 2, 3, 1, 2, 0, 2, 1, 1, 2, 3, 1, 2, 2, 0, 1, 1, 3, 2, 2, 1, 1, 1, 0, 2, 3, 2, 2, 1, 1, 1, 2, 0],
  parents := [0, 3, 0, 6, 2, 2, 4, 4, 2, 1, 4, 1, 6, 6, 3, 3, 2, 3, 2, 6, 2, 2, 4, 4, 2, 3, 4, 3, 6, 6, 3, 3, 2, 3, 4, 6, 4, 2, 4, 4, 2, 3, 5, 6, 2, 5, 5, 5, 2, 3, 4, 6, 6, 6, 6, 3, 2, 3, 4, 7, 7, 7, 3, 7],
  demands := [(0, 3), (1, 2)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0141_valid : lpqSparseCertificateCheck lpqK8Cert0141 = true := by
  decide +kernel

theorem lpqK8Cert0141_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0141 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0141_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0141.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0141 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0141 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0141 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0141 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0141 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0141 lpqK8Cert0141_semantic_valid) s

theorem lpqK8Cert0141_real_primal_bound (x : Fin lpqK8Cert0141.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0141 x) :
    lpqSparsePrimalObjective lpqK8Cert0141 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0141 lpqK8Cert0141_valid x h

def lpqK8Cert0142 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 339,
  edges := [(0, 6), (1, 3), (1, 7), (2, 4), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 3, 1, 2, 3, 0, 2, 1, 3, 2, 2, 1, 3, 2, 0, 3, 1, 2, 2, 1, 2, 1, 3, 0, 2, 1, 1, 2, 2, 3, 1, 2, 0, 1, 1, 2, 3, 2, 2, 1, 1, 0, 2, 1, 1, 2, 2, 1, 1, 2, 0, 1, 2, 1, 1, 2, 2, 1, 1, 0],
  parents := [0, 3, 4, 6, 6, 3, 0, 6, 6, 1, 7, 1, 5, 3, 3, 1, 6, 7, 2, 5, 2, 4, 4, 2, 6, 3, 7, 3, 5, 3, 3, 1, 6, 7, 4, 5, 4, 4, 4, 2, 6, 3, 4, 5, 5, 5, 3, 5, 6, 3, 4, 6, 6, 3, 6, 6, 6, 7, 7, 1, 2, 7, 7, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0142_valid : lpqSparseCertificateCheck lpqK8Cert0142 = true := by
  decide +kernel

theorem lpqK8Cert0142_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0142 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0142_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0142.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0142 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0142 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0142 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0142 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0142 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0142 lpqK8Cert0142_semantic_valid) s

theorem lpqK8Cert0142_real_primal_bound (x : Fin lpqK8Cert0142.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0142 x) :
    lpqSparsePrimalObjective lpqK8Cert0142 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0142 lpqK8Cert0142_valid x h

def lpqK8Cert0143 : LPQSparseCertificate := {
  vertexCount := 8,
  sourceIndex := 340,
  edges := [(0, 7), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)],
  sideColors := [0, 1, 1, 1, 0, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 2, 1, 3, 0, 2, 2, 1, 1, 3, 2, 3, 2, 0, 2, 1, 3, 1, 2, 3, 2, 2, 0, 3, 1, 1, 2, 2, 1, 1, 3, 0, 2, 2, 1, 2, 1, 3, 1, 2, 0, 2, 1, 2, 3, 1, 1, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 0],
  parents := [0, 4, 4, 5, 7, 7, 7, 0, 7, 1, 4, 5, 1, 1, 2, 4, 7, 4, 2, 6, 2, 1, 2, 4, 7, 5, 6, 3, 1, 3, 3, 5, 7, 4, 4, 5, 4, 1, 2, 4, 7, 5, 4, 5, 1, 5, 3, 5, 7, 4, 6, 6, 2, 3, 6, 6, 7, 4, 4, 5, 7, 7, 7, 7],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK8Cert0143_valid : lpqSparseCertificateCheck lpqK8Cert0143 = true := by
  decide +kernel

theorem lpqK8Cert0143_semantic_valid : lpqSparseGraphSemanticCheck lpqK8Cert0143 = true := by
  classical
  decide +kernel

theorem lpqK8Cert0143_distances_are_shortest :
    ∀ s : Fin lpqK8Cert0143.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0143 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK8Cert0143 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK8Cert0143 u.val v.val) s
        (lpqSparseDistanceAt lpqK8Cert0143 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK8Cert0143 (lpqSparseGraphSemanticCheck_sound lpqK8Cert0143 lpqK8Cert0143_semantic_valid) s

theorem lpqK8Cert0143_real_primal_bound (x : Fin lpqK8Cert0143.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK8Cert0143 x) :
    lpqSparsePrimalObjective lpqK8Cert0143 x ≤ (8 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK8Cert0143 lpqK8Cert0143_valid x h

end Erdos23
