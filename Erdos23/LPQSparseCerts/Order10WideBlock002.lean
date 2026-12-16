module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0096 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 421,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 4, 4, 4, 3, 1, 3, 2, 2, 2, 4, 0, 2, 2, 3, 3, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 9, 8, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 9, 9, 9, 0, 2, 2, 8, 7, 8, 3, 9, 9, 9, 0, 3, 0, 9, 9, 9, 8, 4, 9, 9, 0, 0, 4, 9, 9, 9, 8, 9, 5, 9, 0, 0, 5, 9, 9, 9, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 7, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 3), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0096_valid : lpqSparseCertificateCheck lpqOrder10Cert0096 = true := by
  decide +kernel

theorem lpqOrder10Cert0096_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0096 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0096_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0096.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0096 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0096 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0096 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0096 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0096 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0096 lpqOrder10Cert0096_semantic_valid) s

theorem lpqOrder10Cert0096_real_primal_bound (x : Fin lpqOrder10Cert0096.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0096 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0096 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0096 lpqOrder10Cert0096_valid x h

def lpqOrder10Cert0097 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 422,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 4, 4, 6, 6, 6, 1, 3, 5, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 4, 6, 2, 2, 0, 2, 2, 5, 3, 1, 4, 6, 2, 2, 2, 0, 2, 5, 3, 1, 4, 6, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 3, 5, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 2, 7, 1, 8, 8, 9, 9, 9, 1, 0, 2, 8, 7, 2, 8, 9, 9, 9, 0, 2, 2, 8, 7, 8, 3, 9, 9, 9, 0, 3, 3, 8, 7, 9, 9, 4, 9, 9, 0, 2, 4, 8, 7, 9, 9, 9, 5, 9, 0, 2, 5, 8, 7, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 2, 8, 7, 8, 8, 9, 9, 9, 0, 8, 2, 8, 7, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 49, 25],
  dualCuts := [(446, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0097_valid : lpqSparseCertificateCheck lpqOrder10Cert0097 = true := by
  decide +kernel

theorem lpqOrder10Cert0097_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0097 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0097_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0097.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0097 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0097 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0097 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0097 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0097 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0097 lpqOrder10Cert0097_semantic_valid) s

theorem lpqOrder10Cert0097_real_primal_bound (x : Fin lpqOrder10Cert0097.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0097 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0097 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0097 lpqOrder10Cert0097_valid x h

def lpqOrder10Cert0098 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 423,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 3, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 0, 0, 8, 7, 2, 8, 9, 9, 9, 0, 2, 2, 8, 7, 8, 3, 9, 9, 9, 0, 3, 3, 9, 7, 9, 9, 4, 9, 9, 0, 0, 4, 9, 7, 9, 9, 9, 5, 9, 0, 0, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 7, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0098_valid : lpqSparseCertificateCheck lpqOrder10Cert0098 = true := by
  decide +kernel

theorem lpqOrder10Cert0098_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0098 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0098_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0098.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0098 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0098 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0098 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0098 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0098 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0098 lpqOrder10Cert0098_semantic_valid) s

theorem lpqOrder10Cert0098_real_primal_bound (x : Fin lpqOrder10Cert0098.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0098 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0098 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0098 lpqOrder10Cert0098_valid x h

def lpqOrder10Cert0099 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 424,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 4, 2, 2, 2, 0, 2, 2, 3, 3, 1, 4, 2, 2, 2, 2, 0, 2, 3, 3, 1, 4, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 1, 7, 1, 9, 9, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 9, 9, 9, 0, 2, 2, 8, 9, 8, 3, 9, 9, 9, 0, 3, 3, 7, 9, 9, 9, 4, 9, 9, 1, 2, 4, 7, 9, 9, 9, 9, 5, 9, 1, 2, 5, 7, 9, 9, 9, 9, 9, 6, 1, 2, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 1, 8, 7, 8, 8, 9, 9, 9, 0, 8, 2, 7, 9, 9, 9, 9, 9, 9, 1, 2, 9],
  demands := [(0, 4), (0, 5), (0, 6)],
  weights := [25, 25, 25],
  dualCuts := [(511, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0099_valid : lpqSparseCertificateCheck lpqOrder10Cert0099 = true := by
  decide +kernel

theorem lpqOrder10Cert0099_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0099 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0099_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0099.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0099 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0099 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0099 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0099 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0099 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0099 lpqOrder10Cert0099_semantic_valid) s

theorem lpqOrder10Cert0099_real_primal_bound (x : Fin lpqOrder10Cert0099.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0099 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0099 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0099 lpqOrder10Cert0099_valid x h

def lpqOrder10Cert0100 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 425,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 9, 9, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 9, 9, 9, 0, 2, 2, 8, 9, 8, 3, 9, 9, 9, 0, 3, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 7, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0100_valid : lpqSparseCertificateCheck lpqOrder10Cert0100 = true := by
  decide +kernel

theorem lpqOrder10Cert0100_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0100 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0100_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0100.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0100 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0100 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0100 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0100 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0100 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0100 lpqOrder10Cert0100_semantic_valid) s

theorem lpqOrder10Cert0100_real_primal_bound (x : Fin lpqOrder10Cert0100.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0100 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0100 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0100 lpqOrder10Cert0100_valid x h

def lpqOrder10Cert0101 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 431,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 4, 4, 3, 3, 3, 1, 3, 2, 2, 4, 0, 2, 5, 5, 5, 3, 1, 4, 2, 4, 2, 0, 5, 5, 5, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 2, 4, 1, 3, 3, 5, 5, 2, 0, 2, 2, 4, 1, 3, 3, 5, 5, 2, 2, 0, 2, 4, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 4, 4, 4, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 7, 7, 1, 8, 8, 9, 9, 9, 1, 0, 7, 8, 7, 2, 8, 9, 9, 9, 0, 2, 7, 8, 7, 8, 3, 9, 9, 9, 0, 3, 7, 7, 7, 8, 8, 4, 9, 9, 9, 0, 4, 7, 7, 8, 8, 9, 5, 9, 9, 0, 5, 7, 7, 8, 8, 9, 9, 6, 9, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 7, 8, 7, 8, 8, 9, 9, 9, 0, 8, 7, 7, 7, 8, 8, 9, 9, 9, 9, 0, 9],
  demands := [(1, 2), (1, 3), (2, 9), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0101_valid : lpqSparseCertificateCheck lpqOrder10Cert0101 = true := by
  decide +kernel

theorem lpqOrder10Cert0101_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0101 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0101_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0101.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0101 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0101 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0101 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0101 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0101 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0101 lpqOrder10Cert0101_semantic_valid) s

theorem lpqOrder10Cert0101_real_primal_bound (x : Fin lpqOrder10Cert0101.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0101 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0101 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0101 lpqOrder10Cert0101_valid x h

def lpqOrder10Cert0102 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 436,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 4, 4, 3, 3, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 3, 3, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 7, 7, 1, 8, 8, 9, 9, 9, 1, 0, 7, 8, 7, 2, 8, 9, 9, 9, 0, 2, 8, 8, 7, 8, 3, 9, 9, 9, 0, 3, 8, 7, 7, 8, 8, 4, 9, 9, 9, 9, 4, 7, 7, 8, 8, 9, 5, 9, 9, 9, 5, 7, 7, 8, 8, 9, 9, 6, 9, 9, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 7, 8, 7, 8, 8, 9, 9, 9, 0, 8, 8, 7, 7, 8, 8, 9, 9, 9, 9, 9, 9],
  demands := [(1, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0102_valid : lpqSparseCertificateCheck lpqOrder10Cert0102 = true := by
  decide +kernel

theorem lpqOrder10Cert0102_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0102 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0102_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0102.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0102 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0102 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0102 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0102 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0102 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0102 lpqOrder10Cert0102_semantic_valid) s

theorem lpqOrder10Cert0102_real_primal_bound (x : Fin lpqOrder10Cert0102.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0102 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0102 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0102 lpqOrder10Cert0102_valid x h

def lpqOrder10Cert0103 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 444,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 4, 4, 4, 3, 1, 3, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 2, 4, 4, 0, 2, 2, 3, 3, 1, 2, 2, 4, 4, 2, 0, 2, 3, 3, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 0, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 9, 8, 8, 4, 9, 9, 0, 0, 4, 9, 9, 8, 8, 9, 5, 9, 0, 0, 5, 9, 9, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 8, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0103_valid : lpqSparseCertificateCheck lpqOrder10Cert0103 = true := by
  decide +kernel

theorem lpqOrder10Cert0103_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0103 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0103_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0103.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0103 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0103 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0103 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0103 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0103 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0103 lpqOrder10Cert0103_semantic_valid) s

theorem lpqOrder10Cert0103_real_primal_bound (x : Fin lpqOrder10Cert0103.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0103 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0103 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0103 lpqOrder10Cert0103_valid x h

def lpqOrder10Cert0104 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 445,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 4, 2, 4, 0, 2, 2, 3, 3, 1, 2, 4, 2, 4, 2, 0, 2, 3, 3, 1, 2, 4, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 1, 0, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 7, 9, 8, 4, 9, 9, 0, 0, 4, 9, 7, 9, 8, 9, 5, 9, 0, 0, 5, 9, 7, 9, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 9, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0104_valid : lpqSparseCertificateCheck lpqOrder10Cert0104 = true := by
  decide +kernel

theorem lpqOrder10Cert0104_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0104 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0104_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0104.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0104 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0104 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0104 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0104 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0104 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0104 lpqOrder10Cert0104_semantic_valid) s

theorem lpqOrder10Cert0104_real_primal_bound (x : Fin lpqOrder10Cert0104.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0104 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0104 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0104 lpqOrder10Cert0104_valid x h

def lpqOrder10Cert0105 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 446,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 2, 2, 4, 0, 2, 2, 3, 3, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 9, 9, 8, 4, 9, 9, 0, 0, 4, 9, 9, 9, 8, 9, 5, 9, 0, 0, 5, 9, 9, 9, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 8, 9, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0105_valid : lpqSparseCertificateCheck lpqOrder10Cert0105 = true := by
  decide +kernel

theorem lpqOrder10Cert0105_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0105 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0105_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0105.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0105 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0105 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0105 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0105 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0105 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0105 lpqOrder10Cert0105_semantic_valid) s

theorem lpqOrder10Cert0105_real_primal_bound (x : Fin lpqOrder10Cert0105.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0105 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0105 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0105 lpqOrder10Cert0105_valid x h

def lpqOrder10Cert0106 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 447,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 4, 4, 2, 2, 0, 2, 2, 5, 3, 1, 4, 4, 2, 2, 2, 0, 2, 5, 3, 1, 4, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 2, 7, 1, 8, 8, 9, 9, 9, 1, 1, 2, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 8, 8, 9, 9, 4, 9, 9, 0, 2, 4, 8, 8, 9, 9, 9, 5, 9, 0, 2, 5, 8, 8, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 2, 8, 8, 8, 8, 9, 9, 9, 0, 8, 2, 8, 8, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0106_valid : lpqSparseCertificateCheck lpqOrder10Cert0106 = true := by
  decide +kernel

theorem lpqOrder10Cert0106_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0106 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0106_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0106.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0106 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0106 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0106 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0106 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0106 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0106 lpqOrder10Cert0106_semantic_valid) s

theorem lpqOrder10Cert0106_real_primal_bound (x : Fin lpqOrder10Cert0106.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0106 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0106 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0106 lpqOrder10Cert0106_valid x h

def lpqOrder10Cert0107 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 448,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 3, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 1, 0, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 9, 7, 9, 9, 4, 9, 9, 0, 0, 4, 9, 7, 9, 9, 9, 5, 9, 0, 0, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0107_valid : lpqSparseCertificateCheck lpqOrder10Cert0107 = true := by
  decide +kernel

theorem lpqOrder10Cert0107_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0107 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0107_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0107.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0107 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0107 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0107 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0107 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0107 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0107 lpqOrder10Cert0107_semantic_valid) s

theorem lpqOrder10Cert0107_real_primal_bound (x : Fin lpqOrder10Cert0107.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0107 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0107 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0107 lpqOrder10Cert0107_valid x h

def lpqOrder10Cert0108 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 449,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 1, 1, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0108_valid : lpqSparseCertificateCheck lpqOrder10Cert0108 = true := by
  decide +kernel

theorem lpqOrder10Cert0108_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0108 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0108_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0108.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0108 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0108 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0108 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0108 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0108 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0108 lpqOrder10Cert0108_semantic_valid) s

theorem lpqOrder10Cert0108_real_primal_bound (x : Fin lpqOrder10Cert0108.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0108 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0108 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0108 lpqOrder10Cert0108_valid x h

def lpqOrder10Cert0109 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 471,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 2, 1, 3, 1, 2, 0, 4, 6, 6, 4, 4, 1, 5, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 4, 6, 2, 0, 2, 4, 4, 5, 1, 3, 4, 6, 2, 2, 0, 4, 4, 5, 1, 3, 2, 4, 2, 4, 4, 0, 2, 3, 3, 1, 2, 4, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 3, 5, 5, 3, 3, 0, 4, 2, 3, 5, 1, 1, 1, 3, 3, 4, 0, 2, 1, 3, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 8, 8, 9, 9, 0, 2, 0, 7, 1, 9, 8, 8, 9, 9, 1, 2, 0, 9, 7, 2, 8, 8, 9, 9, 0, 2, 2, 9, 7, 8, 3, 8, 9, 9, 0, 3, 2, 9, 7, 8, 8, 4, 9, 9, 0, 4, 2, 9, 7, 9, 8, 8, 5, 9, 0, 2, 5, 9, 7, 9, 8, 8, 9, 6, 0, 2, 6, 7, 7, 9, 8, 8, 9, 9, 7, 2, 0, 9, 7, 8, 8, 8, 9, 9, 0, 8, 2, 9, 7, 9, 8, 8, 9, 9, 0, 2, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 5), (3, 6), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ))), (446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0109_valid : lpqSparseCertificateCheck lpqOrder10Cert0109 = true := by
  decide +kernel

theorem lpqOrder10Cert0109_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0109 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0109_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0109.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0109 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0109 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0109 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0109 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0109 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0109 lpqOrder10Cert0109_semantic_valid) s

theorem lpqOrder10Cert0109_real_primal_bound (x : Fin lpqOrder10Cert0109.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0109 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0109 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0109 lpqOrder10Cert0109_valid x h

def lpqOrder10Cert0110 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 472,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 2, 1, 3, 1, 2, 0, 2, 4, 4, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 4, 4, 2, 0, 2, 4, 4, 5, 1, 3, 4, 4, 2, 2, 0, 4, 4, 5, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 3, 5, 5, 3, 3, 0, 4, 2, 3, 3, 1, 1, 1, 3, 3, 4, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 8, 8, 9, 9, 0, 2, 0, 7, 1, 9, 8, 8, 9, 9, 1, 2, 1, 9, 9, 2, 8, 8, 9, 9, 0, 2, 2, 9, 9, 8, 3, 8, 9, 9, 0, 3, 2, 9, 9, 8, 8, 4, 9, 9, 0, 4, 2, 9, 9, 9, 8, 8, 5, 9, 0, 2, 5, 9, 9, 9, 8, 8, 9, 6, 0, 2, 6, 7, 7, 9, 8, 8, 9, 9, 7, 2, 0, 9, 9, 8, 8, 8, 9, 9, 0, 8, 2, 9, 9, 9, 8, 8, 9, 9, 0, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (3, 5), (3, 6), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0110_valid : lpqSparseCertificateCheck lpqOrder10Cert0110 = true := by
  decide +kernel

theorem lpqOrder10Cert0110_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0110 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0110_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0110.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0110 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0110 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0110 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0110 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0110 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0110 lpqOrder10Cert0110_semantic_valid) s

theorem lpqOrder10Cert0110_real_primal_bound (x : Fin lpqOrder10Cert0110.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0110 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0110 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0110 lpqOrder10Cert0110_valid x h

def lpqOrder10Cert0111 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 474,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 2, 1, 3, 1, 2, 0, 4, 4, 6, 4, 4, 1, 5, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 4, 6, 2, 2, 0, 4, 4, 5, 1, 3, 2, 4, 2, 2, 4, 0, 2, 3, 3, 1, 2, 4, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 3, 5, 1, 1, 1, 3, 3, 4, 0, 2, 1, 3, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 9, 9, 0, 2, 0, 7, 1, 9, 9, 8, 9, 9, 1, 2, 0, 9, 7, 2, 8, 8, 9, 9, 0, 2, 2, 9, 7, 8, 3, 8, 9, 9, 0, 3, 3, 9, 7, 8, 8, 4, 9, 9, 0, 4, 2, 9, 7, 9, 9, 8, 5, 9, 0, 2, 5, 9, 7, 9, 9, 8, 9, 6, 0, 2, 6, 7, 7, 9, 9, 8, 9, 9, 7, 2, 0, 9, 7, 8, 8, 8, 9, 9, 0, 8, 2, 9, 7, 9, 9, 8, 9, 9, 0, 2, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0111_valid : lpqSparseCertificateCheck lpqOrder10Cert0111 = true := by
  decide +kernel

theorem lpqOrder10Cert0111_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0111 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0111_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0111.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0111 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0111 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0111 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0111 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0111 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0111 lpqOrder10Cert0111_semantic_valid) s

theorem lpqOrder10Cert0111_real_primal_bound (x : Fin lpqOrder10Cert0111.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0111 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0111 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0111 lpqOrder10Cert0111_valid x h

def lpqOrder10Cert0112 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 475,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 2, 1, 3, 1, 2, 0, 2, 2, 4, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 4, 4, 2, 2, 0, 4, 4, 5, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 5, 3, 3, 0, 4, 2, 3, 3, 1, 1, 1, 3, 3, 4, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 9, 9, 0, 2, 0, 7, 1, 9, 9, 8, 9, 9, 1, 2, 1, 9, 9, 2, 8, 8, 9, 9, 0, 2, 2, 9, 9, 8, 3, 8, 9, 9, 0, 3, 3, 9, 9, 8, 8, 4, 9, 9, 0, 4, 2, 9, 9, 9, 9, 8, 5, 9, 0, 2, 5, 9, 9, 9, 9, 8, 9, 6, 0, 2, 6, 7, 7, 9, 9, 8, 9, 9, 7, 2, 0, 9, 9, 8, 8, 8, 9, 9, 0, 8, 2, 9, 9, 9, 9, 8, 9, 9, 0, 2, 9],
  demands := [(0, 4), (1, 4), (4, 5), (4, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0112_valid : lpqSparseCertificateCheck lpqOrder10Cert0112 = true := by
  decide +kernel

theorem lpqOrder10Cert0112_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0112 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0112_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0112.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0112 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0112 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0112 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0112 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0112 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0112 lpqOrder10Cert0112_semantic_valid) s

theorem lpqOrder10Cert0112_real_primal_bound (x : Fin lpqOrder10Cert0112.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0112 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0112 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0112 lpqOrder10Cert0112_valid x h

def lpqOrder10Cert0113 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 477,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 4, 4, 4, 4, 4, 1, 5, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 3, 5, 1, 1, 1, 3, 3, 4, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 0, 7, 1, 9, 9, 9, 9, 9, 1, 2, 0, 9, 7, 2, 8, 8, 9, 9, 0, 2, 2, 9, 7, 8, 3, 8, 9, 9, 0, 3, 3, 9, 7, 8, 8, 4, 9, 9, 0, 4, 4, 9, 7, 9, 9, 9, 5, 9, 0, 2, 5, 9, 7, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 0, 9, 7, 8, 8, 8, 9, 9, 0, 8, 2, 9, 7, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0113_valid : lpqSparseCertificateCheck lpqOrder10Cert0113 = true := by
  decide +kernel

theorem lpqOrder10Cert0113_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0113 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0113_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0113.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0113 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0113 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0113 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0113 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0113 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0113 lpqOrder10Cert0113_semantic_valid) s

theorem lpqOrder10Cert0113_real_primal_bound (x : Fin lpqOrder10Cert0113.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0113 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0113 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0113 lpqOrder10Cert0113_valid x h

def lpqOrder10Cert0114 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 478,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 3, 3, 1, 1, 1, 3, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 0, 7, 1, 9, 9, 9, 9, 9, 1, 2, 1, 9, 9, 2, 8, 8, 9, 9, 0, 2, 2, 9, 9, 8, 3, 8, 9, 9, 0, 3, 3, 9, 9, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 2, 5, 9, 9, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 0, 9, 9, 8, 8, 8, 9, 9, 0, 8, 2, 9, 9, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0114_valid : lpqSparseCertificateCheck lpqOrder10Cert0114 = true := by
  decide +kernel

theorem lpqOrder10Cert0114_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0114 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0114_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0114.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0114 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0114 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0114 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0114 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0114 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0114 lpqOrder10Cert0114_semantic_valid) s

theorem lpqOrder10Cert0114_real_primal_bound (x : Fin lpqOrder10Cert0114.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0114 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0114 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0114 lpqOrder10Cert0114_valid x h

def lpqOrder10Cert0115 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 483,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 5, 3, 3, 1, 4, 2, 2, 0, 3, 5, 5, 3, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 5, 5, 2, 0, 2, 4, 4, 4, 1, 3, 5, 5, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 4, 4, 0, 2, 2, 3, 1, 3, 3, 2, 4, 4, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 1, 4, 4, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0],
  parents := [0, 7, 9, 8, 8, 9, 9, 0, 2, 7, 7, 1, 9, 8, 8, 9, 9, 1, 2, 7, 7, 7, 2, 8, 8, 9, 9, 9, 2, 2, 7, 7, 8, 3, 8, 9, 9, 9, 3, 2, 7, 7, 8, 8, 4, 9, 9, 9, 4, 2, 7, 7, 9, 8, 8, 5, 9, 9, 2, 5, 7, 7, 9, 8, 8, 9, 6, 9, 2, 6, 7, 7, 9, 8, 8, 9, 9, 7, 2, 7, 7, 7, 8, 8, 8, 9, 9, 9, 8, 2, 7, 7, 9, 8, 8, 9, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0115_valid : lpqSparseCertificateCheck lpqOrder10Cert0115 = true := by
  decide +kernel

theorem lpqOrder10Cert0115_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0115 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0115_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0115.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0115 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0115 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0115 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0115 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0115 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0115 lpqOrder10Cert0115_semantic_valid) s

theorem lpqOrder10Cert0115_real_primal_bound (x : Fin lpqOrder10Cert0115.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0115 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0115 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0115 lpqOrder10Cert0115_valid x h

def lpqOrder10Cert0116 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 484,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 5, 3, 3, 1, 4, 2, 2, 0, 3, 3, 5, 3, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 5, 5, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 3, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 4, 4, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 1, 2, 0],
  parents := [0, 7, 9, 9, 8, 9, 9, 0, 2, 7, 7, 1, 9, 9, 8, 9, 9, 1, 2, 7, 7, 7, 2, 8, 8, 9, 9, 9, 2, 2, 7, 7, 8, 3, 8, 9, 9, 9, 3, 3, 7, 7, 8, 8, 4, 9, 9, 9, 4, 2, 7, 7, 9, 9, 8, 5, 9, 9, 2, 5, 7, 7, 9, 9, 8, 9, 6, 9, 2, 6, 7, 7, 9, 9, 8, 9, 9, 7, 2, 7, 7, 7, 8, 8, 8, 9, 9, 9, 8, 2, 7, 7, 9, 9, 8, 9, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8), (4, 5), (4, 6), (4, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0116_valid : lpqSparseCertificateCheck lpqOrder10Cert0116 = true := by
  decide +kernel

theorem lpqOrder10Cert0116_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0116 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0116_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0116.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0116 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0116 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0116 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0116 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0116 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0116 lpqOrder10Cert0116_semantic_valid) s

theorem lpqOrder10Cert0116_real_primal_bound (x : Fin lpqOrder10Cert0116.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0116 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0116 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0116 lpqOrder10Cert0116_valid x h

def lpqOrder10Cert0117 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 485,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 4, 2, 2, 0, 3, 3, 3, 3, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 4, 4, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 7, 7, 1, 9, 9, 9, 9, 9, 1, 2, 7, 7, 7, 2, 8, 8, 9, 9, 9, 2, 2, 7, 7, 8, 3, 8, 9, 9, 9, 3, 3, 7, 7, 8, 8, 4, 9, 9, 9, 4, 4, 7, 7, 9, 9, 9, 5, 9, 9, 2, 5, 7, 7, 9, 9, 9, 9, 6, 9, 2, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 7, 7, 7, 8, 8, 8, 9, 9, 9, 8, 2, 7, 7, 9, 9, 9, 9, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0117_valid : lpqSparseCertificateCheck lpqOrder10Cert0117 = true := by
  decide +kernel

theorem lpqOrder10Cert0117_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0117 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0117_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0117.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0117 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0117 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0117 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0117 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0117 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0117 lpqOrder10Cert0117_semantic_valid) s

theorem lpqOrder10Cert0117_real_primal_bound (x : Fin lpqOrder10Cert0117.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0117 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0117 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0117 lpqOrder10Cert0117_valid x h

def lpqOrder10Cert0118 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 487,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 4, 4, 5, 5, 5, 1, 3, 4, 2, 4, 0, 2, 3, 3, 3, 3, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 2, 3, 5, 3, 3, 0, 2, 2, 4, 2, 1, 3, 5, 3, 3, 2, 0, 2, 4, 2, 1, 3, 5, 3, 3, 2, 2, 0, 4, 2, 1, 1, 1, 3, 3, 4, 4, 4, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 2, 4, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 8, 7, 1, 8, 8, 9, 9, 9, 1, 0, 8, 8, 7, 2, 8, 9, 9, 9, 0, 2, 8, 8, 7, 8, 3, 9, 9, 9, 0, 3, 8, 8, 7, 8, 8, 4, 9, 9, 0, 9, 4, 8, 7, 8, 8, 9, 5, 9, 0, 9, 5, 8, 7, 8, 8, 9, 9, 6, 0, 9, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 8, 8, 7, 8, 8, 9, 9, 9, 0, 8, 8, 8, 7, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(1, 2), (1, 3), (1, 9), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0118_valid : lpqSparseCertificateCheck lpqOrder10Cert0118 = true := by
  decide +kernel

theorem lpqOrder10Cert0118_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0118 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0118_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0118.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0118 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0118 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0118 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0118 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0118 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0118 lpqOrder10Cert0118_semantic_valid) s

theorem lpqOrder10Cert0118_real_primal_bound (x : Fin lpqOrder10Cert0118.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0118 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0118 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0118 lpqOrder10Cert0118_valid x h

def lpqOrder10Cert0119 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 488,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 3, 3, 3, 3, 2, 2, 0, 4, 2, 1, 1, 1, 3, 3, 4, 4, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 8, 7, 1, 8, 8, 9, 9, 9, 1, 1, 8, 8, 8, 2, 8, 9, 9, 9, 0, 2, 8, 8, 8, 8, 3, 9, 9, 9, 0, 3, 8, 8, 8, 8, 8, 4, 9, 9, 0, 9, 4, 8, 8, 8, 8, 9, 5, 9, 0, 9, 5, 8, 8, 8, 8, 9, 9, 6, 0, 9, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 8, 8, 8, 8, 8, 9, 9, 9, 0, 8, 8, 8, 8, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0119_valid : lpqSparseCertificateCheck lpqOrder10Cert0119 = true := by
  decide +kernel

theorem lpqOrder10Cert0119_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0119 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0119_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0119.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0119 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0119 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0119 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0119 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0119 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0119 lpqOrder10Cert0119_semantic_valid) s

theorem lpqOrder10Cert0119_real_primal_bound (x : Fin lpqOrder10Cert0119.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0119 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0119 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0119 lpqOrder10Cert0119_valid x h

def lpqOrder10Cert0120 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 500,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 4, 4, 4, 3, 1, 3, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 4, 4, 4, 0, 2, 2, 3, 3, 1, 2, 4, 4, 4, 2, 0, 2, 3, 3, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 0, 7, 1, 8, 8, 9, 9, 9, 1, 1, 0, 8, 8, 2, 8, 9, 9, 9, 0, 2, 0, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 7, 8, 8, 4, 9, 9, 0, 0, 4, 9, 7, 8, 8, 9, 5, 9, 0, 0, 5, 9, 7, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 8, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0120_valid : lpqSparseCertificateCheck lpqOrder10Cert0120 = true := by
  decide +kernel

theorem lpqOrder10Cert0120_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0120 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0120_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0120.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0120 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0120 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0120 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0120 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0120 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0120 lpqOrder10Cert0120_semantic_valid) s

theorem lpqOrder10Cert0120_real_primal_bound (x : Fin lpqOrder10Cert0120.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0120 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0120 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0120 lpqOrder10Cert0120_valid x h

def lpqOrder10Cert0121 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 501,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 4, 4, 3, 1, 3, 2, 4, 2, 2, 0, 4, 4, 3, 1, 3, 2, 4, 2, 4, 4, 0, 2, 3, 3, 1, 2, 4, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 1, 3, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 8, 8, 8, 9, 9, 1, 0, 0, 8, 7, 2, 8, 8, 9, 9, 0, 2, 2, 8, 7, 8, 3, 8, 9, 9, 0, 3, 0, 8, 7, 8, 8, 4, 9, 9, 0, 4, 0, 9, 7, 9, 8, 8, 5, 9, 0, 0, 5, 9, 7, 9, 8, 8, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 7, 8, 8, 8, 9, 9, 0, 8, 0, 9, 7, 9, 8, 8, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (306, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0121_valid : lpqSparseCertificateCheck lpqOrder10Cert0121 = true := by
  decide +kernel

theorem lpqOrder10Cert0121_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0121 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0121_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0121.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0121 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0121 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0121 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0121 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0121 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0121 lpqOrder10Cert0121_semantic_valid) s

theorem lpqOrder10Cert0121_real_primal_bound (x : Fin lpqOrder10Cert0121.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0121 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0121 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0121 lpqOrder10Cert0121_valid x h

def lpqOrder10Cert0122 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 502,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 4, 4, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 4, 4, 3, 1, 3, 2, 4, 2, 2, 0, 4, 4, 3, 1, 3, 4, 2, 2, 4, 4, 0, 2, 3, 3, 1, 4, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 3, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 1, 7, 1, 9, 8, 8, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 9, 9, 0, 2, 2, 8, 7, 8, 3, 8, 9, 9, 0, 3, 2, 8, 7, 8, 8, 4, 9, 9, 0, 4, 2, 7, 9, 9, 8, 8, 5, 9, 1, 2, 5, 7, 9, 9, 8, 8, 9, 6, 1, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 1, 8, 7, 8, 8, 8, 9, 9, 0, 8, 2, 7, 9, 9, 8, 8, 9, 9, 1, 2, 9],
  demands := [(0, 5), (0, 6), (1, 3), (1, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(305, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0122_valid : lpqSparseCertificateCheck lpqOrder10Cert0122 = true := by
  decide +kernel

theorem lpqOrder10Cert0122_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0122 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0122_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0122.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0122 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0122 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0122 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0122 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0122 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0122 lpqOrder10Cert0122_semantic_valid) s

theorem lpqOrder10Cert0122_real_primal_bound (x : Fin lpqOrder10Cert0122.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0122 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0122 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0122 lpqOrder10Cert0122_valid x h

def lpqOrder10Cert0123 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 503,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 4, 4, 3, 1, 3, 2, 4, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 9, 8, 8, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 9, 9, 0, 2, 2, 8, 7, 8, 3, 8, 9, 9, 0, 3, 0, 8, 7, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 8, 8, 5, 9, 0, 0, 5, 9, 9, 9, 8, 8, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 7, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 8, 8, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0123_valid : lpqSparseCertificateCheck lpqOrder10Cert0123 = true := by
  decide +kernel

theorem lpqOrder10Cert0123_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0123 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0123_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0123.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0123 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0123 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0123 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0123 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0123 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0123 lpqOrder10Cert0123_semantic_valid) s

theorem lpqOrder10Cert0123_real_primal_bound (x : Fin lpqOrder10Cert0123.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0123 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0123 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0123 lpqOrder10Cert0123_valid x h

def lpqOrder10Cert0124 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 504,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 4, 4, 3, 1, 3, 2, 4, 2, 2, 4, 0, 2, 3, 3, 1, 2, 4, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 1, 3, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 8, 8, 8, 9, 9, 1, 0, 0, 8, 7, 2, 8, 8, 9, 9, 0, 2, 2, 8, 7, 8, 3, 8, 9, 9, 0, 3, 3, 8, 7, 8, 8, 4, 9, 9, 0, 4, 0, 9, 7, 9, 9, 8, 5, 9, 0, 0, 5, 9, 7, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 7, 8, 8, 8, 9, 9, 0, 8, 0, 9, 7, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0124_valid : lpqSparseCertificateCheck lpqOrder10Cert0124 = true := by
  decide +kernel

theorem lpqOrder10Cert0124_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0124 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0124_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0124.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0124 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0124 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0124 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0124 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0124 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0124 lpqOrder10Cert0124_semantic_valid) s

theorem lpqOrder10Cert0124_real_primal_bound (x : Fin lpqOrder10Cert0124.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0124 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0124 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0124 lpqOrder10Cert0124_valid x h

def lpqOrder10Cert0125 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 505,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 4, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 4, 4, 3, 1, 3, 4, 2, 2, 2, 4, 0, 2, 3, 3, 1, 4, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 3, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 1, 7, 1, 9, 9, 8, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 9, 9, 0, 2, 2, 8, 9, 8, 3, 8, 9, 9, 0, 3, 3, 8, 7, 8, 8, 4, 9, 9, 0, 4, 2, 7, 9, 9, 9, 8, 5, 9, 1, 2, 5, 7, 9, 9, 9, 8, 9, 6, 1, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 1, 8, 7, 8, 8, 8, 9, 9, 0, 8, 2, 7, 9, 9, 9, 8, 9, 9, 1, 2, 9],
  demands := [(0, 5), (0, 6), (1, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ))), (446, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0125_valid : lpqSparseCertificateCheck lpqOrder10Cert0125 = true := by
  decide +kernel

theorem lpqOrder10Cert0125_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0125 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0125_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0125.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0125 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0125 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0125 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0125 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0125 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0125 lpqOrder10Cert0125_semantic_valid) s

theorem lpqOrder10Cert0125_real_primal_bound (x : Fin lpqOrder10Cert0125.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0125 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0125 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0125 lpqOrder10Cert0125_valid x h

def lpqOrder10Cert0126 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 506,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 9, 9, 8, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 9, 9, 0, 2, 2, 8, 9, 8, 3, 8, 9, 9, 0, 3, 3, 8, 7, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 9, 8, 5, 9, 0, 0, 5, 9, 9, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 7, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0126_valid : lpqSparseCertificateCheck lpqOrder10Cert0126 = true := by
  decide +kernel

theorem lpqOrder10Cert0126_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0126 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0126_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0126.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0126 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0126 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0126 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0126 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0126 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0126 lpqOrder10Cert0126_semantic_valid) s

theorem lpqOrder10Cert0126_real_primal_bound (x : Fin lpqOrder10Cert0126.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0126 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0126 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0126 lpqOrder10Cert0126_valid x h

def lpqOrder10Cert0127 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 507,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 4, 4, 4, 6, 6, 1, 3, 5, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 4, 6, 2, 2, 2, 0, 2, 5, 3, 1, 4, 6, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 3, 5, 5, 0, 2, 4, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 3, 5, 1, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 2, 7, 1, 8, 8, 8, 9, 9, 1, 0, 2, 8, 7, 2, 8, 8, 9, 9, 0, 2, 2, 8, 7, 8, 3, 8, 9, 9, 0, 3, 3, 8, 7, 8, 8, 4, 9, 9, 0, 4, 4, 8, 7, 9, 9, 9, 5, 9, 0, 2, 5, 8, 7, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 2, 8, 7, 8, 8, 8, 9, 9, 0, 8, 2, 8, 7, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(446, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0127_valid : lpqSparseCertificateCheck lpqOrder10Cert0127 = true := by
  decide +kernel

theorem lpqOrder10Cert0127_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0127 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0127_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0127.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0127 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0127 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0127 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0127 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0127 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0127 lpqOrder10Cert0127_semantic_valid) s

theorem lpqOrder10Cert0127_real_primal_bound (x : Fin lpqOrder10Cert0127.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0127 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0127 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0127 lpqOrder10Cert0127_valid x h

def lpqOrder10Cert0128 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 508,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 4, 4, 4, 4, 4, 1, 3, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 8, 8, 8, 9, 9, 1, 0, 0, 8, 7, 2, 8, 8, 9, 9, 0, 2, 2, 8, 7, 8, 3, 8, 9, 9, 0, 3, 3, 8, 7, 8, 8, 4, 9, 9, 0, 4, 4, 9, 7, 9, 9, 9, 5, 9, 0, 0, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 7, 8, 8, 8, 9, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0128_valid : lpqSparseCertificateCheck lpqOrder10Cert0128 = true := by
  decide +kernel

theorem lpqOrder10Cert0128_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0128 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0128_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0128.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0128 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0128 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0128 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0128 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0128 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0128 lpqOrder10Cert0128_semantic_valid) s

theorem lpqOrder10Cert0128_real_primal_bound (x : Fin lpqOrder10Cert0128.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0128 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0128 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0128 lpqOrder10Cert0128_valid x h

def lpqOrder10Cert0129 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 509,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 2, 2, 2, 2, 0, 2, 3, 3, 1, 4, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 1, 7, 1, 9, 9, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 9, 9, 0, 2, 2, 8, 9, 8, 3, 8, 9, 9, 0, 3, 3, 8, 9, 8, 8, 4, 9, 9, 0, 4, 4, 7, 9, 9, 9, 9, 5, 9, 1, 2, 5, 7, 9, 9, 9, 9, 9, 6, 1, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 1, 8, 7, 8, 8, 8, 9, 9, 0, 8, 2, 7, 9, 9, 9, 9, 9, 9, 1, 2, 9],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0129_valid : lpqSparseCertificateCheck lpqOrder10Cert0129 = true := by
  decide +kernel

theorem lpqOrder10Cert0129_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0129 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0129_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0129.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0129 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0129 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0129 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0129 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0129 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0129 lpqOrder10Cert0129_semantic_valid) s

theorem lpqOrder10Cert0129_real_primal_bound (x : Fin lpqOrder10Cert0129.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0129 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0129 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0129 lpqOrder10Cert0129_valid x h

def lpqOrder10Cert0130 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 510,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 9, 9, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 8, 9, 9, 0, 2, 2, 8, 9, 8, 3, 8, 9, 9, 0, 3, 3, 8, 9, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 7, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0130_valid : lpqSparseCertificateCheck lpqOrder10Cert0130 = true := by
  decide +kernel

theorem lpqOrder10Cert0130_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0130 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0130_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0130.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0130 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0130 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0130 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0130 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0130 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0130 lpqOrder10Cert0130_semantic_valid) s

theorem lpqOrder10Cert0130_real_primal_bound (x : Fin lpqOrder10Cert0130.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0130 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0130 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0130 lpqOrder10Cert0130_valid x h

def lpqOrder10Cert0131 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 517,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 4, 4, 3, 1, 3, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 8, 8, 8, 9, 9, 1, 1, 1, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 0, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 8, 8, 5, 9, 0, 0, 5, 9, 9, 9, 8, 8, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 8, 8, 9, 9, 0, 0, 9],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0131_valid : lpqSparseCertificateCheck lpqOrder10Cert0131 = true := by
  decide +kernel

theorem lpqOrder10Cert0131_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0131 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0131_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0131.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0131 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0131 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0131 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0131 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0131 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0131 lpqOrder10Cert0131_semantic_valid) s

theorem lpqOrder10Cert0131_real_primal_bound (x : Fin lpqOrder10Cert0131.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0131 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0131 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0131 lpqOrder10Cert0131_valid x h

def lpqOrder10Cert0132 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 518,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 8, 8, 8, 9, 9, 1, 1, 1, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 9, 8, 5, 9, 0, 0, 5, 9, 9, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0132_valid : lpqSparseCertificateCheck lpqOrder10Cert0132 = true := by
  decide +kernel

theorem lpqOrder10Cert0132_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0132 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0132_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0132.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0132 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0132 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0132 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0132 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0132 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0132 lpqOrder10Cert0132_semantic_valid) s

theorem lpqOrder10Cert0132_real_primal_bound (x : Fin lpqOrder10Cert0132.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0132 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0132 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0132 lpqOrder10Cert0132_valid x h

def lpqOrder10Cert0133 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 519,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 8, 8, 8, 9, 9, 1, 1, 0, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 7, 9, 9, 9, 5, 9, 0, 0, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0133_valid : lpqSparseCertificateCheck lpqOrder10Cert0133 = true := by
  decide +kernel

theorem lpqOrder10Cert0133_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0133 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0133_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0133.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0133 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0133 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0133 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0133 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0133 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0133 lpqOrder10Cert0133_semantic_valid) s

theorem lpqOrder10Cert0133_real_primal_bound (x : Fin lpqOrder10Cert0133.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0133 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0133 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0133 lpqOrder10Cert0133_valid x h

def lpqOrder10Cert0134 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 520,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 0, 7, 1, 8, 8, 8, 9, 9, 1, 1, 1, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0134_valid : lpqSparseCertificateCheck lpqOrder10Cert0134 = true := by
  decide +kernel

theorem lpqOrder10Cert0134_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0134 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0134_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0134.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0134 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0134 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0134 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0134 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0134 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0134 lpqOrder10Cert0134_semantic_valid) s

theorem lpqOrder10Cert0134_real_primal_bound (x : Fin lpqOrder10Cert0134.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0134 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0134 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0134 lpqOrder10Cert0134_valid x h

def lpqOrder10Cert0135 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 528,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 4, 4, 2, 4, 0, 2, 2, 5, 3, 1, 4, 4, 2, 4, 2, 0, 2, 5, 3, 1, 4, 4, 2, 4, 2, 2, 0, 5, 3, 1, 1, 1, 3, 3, 5, 5, 5, 0, 2, 4, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 3, 3, 1, 3, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 9, 0, 0, 2, 7, 1, 8, 8, 9, 9, 9, 1, 1, 2, 8, 8, 2, 8, 9, 9, 9, 0, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 2, 8, 8, 9, 8, 4, 9, 9, 0, 2, 4, 8, 8, 9, 8, 9, 5, 9, 0, 2, 5, 8, 8, 9, 8, 9, 9, 6, 0, 2, 6, 7, 7, 8, 8, 9, 9, 9, 7, 0, 2, 8, 8, 8, 8, 9, 9, 9, 0, 8, 2, 8, 8, 9, 8, 9, 9, 9, 0, 2, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (3, 4), (3, 5), (3, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0135_valid : lpqSparseCertificateCheck lpqOrder10Cert0135 = true := by
  decide +kernel

theorem lpqOrder10Cert0135_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0135 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0135_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0135.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0135 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0135 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0135 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0135 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0135 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0135 lpqOrder10Cert0135_semantic_valid) s

theorem lpqOrder10Cert0135_real_primal_bound (x : Fin lpqOrder10Cert0135.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0135 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0135 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0135 lpqOrder10Cert0135_valid x h

def lpqOrder10Cert0136 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 529,
  edges := [(0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 4, 4, 4, 6, 6, 1, 3, 5, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 4, 4, 3, 1, 3, 4, 6, 2, 2, 4, 0, 2, 5, 3, 1, 4, 6, 2, 2, 4, 2, 0, 5, 3, 1, 1, 1, 3, 3, 3, 5, 5, 0, 2, 4, 1, 3, 1, 1, 1, 3, 3, 2, 0, 2, 3, 5, 1, 1, 3, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 2, 7, 1, 8, 8, 8, 9, 9, 1, 0, 2, 8, 7, 2, 8, 8, 9, 9, 0, 2, 2, 8, 7, 8, 3, 8, 9, 9, 0, 3, 3, 8, 7, 8, 8, 4, 9, 9, 0, 4, 2, 8, 7, 9, 9, 8, 5, 9, 0, 2, 5, 8, 7, 9, 9, 8, 9, 6, 0, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 2, 8, 7, 8, 8, 8, 9, 9, 0, 8, 2, 8, 7, 9, 9, 8, 9, 9, 0, 2, 9],
  demands := [(0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (8, ((1 : ℚ) / (2 : ℚ))), (310, ((49 : ℚ) / (2 : ℚ))), (446, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0136_valid : lpqSparseCertificateCheck lpqOrder10Cert0136 = true := by
  decide +kernel

theorem lpqOrder10Cert0136_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0136 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0136_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0136.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0136 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0136 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0136 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0136 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0136 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0136 lpqOrder10Cert0136_semantic_valid) s

theorem lpqOrder10Cert0136_real_primal_bound (x : Fin lpqOrder10Cert0136.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0136 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0136 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0136 lpqOrder10Cert0136_valid x h

def lpqOrder10Cert0137 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 530,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 4, 4, 2, 2, 4, 0, 2, 5, 3, 1, 4, 4, 2, 2, 4, 2, 0, 5, 3, 1, 1, 1, 3, 3, 3, 5, 5, 0, 2, 4, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 3, 3, 1, 1, 3, 1, 1, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 0, 2, 7, 1, 8, 8, 8, 9, 9, 1, 1, 2, 8, 8, 2, 8, 8, 9, 9, 0, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 2, 8, 8, 9, 9, 8, 5, 9, 0, 2, 5, 8, 8, 9, 9, 8, 9, 6, 0, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 0, 2, 8, 8, 8, 8, 8, 9, 9, 0, 8, 2, 8, 8, 9, 9, 8, 9, 9, 0, 2, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(304, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0137_valid : lpqSparseCertificateCheck lpqOrder10Cert0137 = true := by
  decide +kernel

theorem lpqOrder10Cert0137_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0137 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0137_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0137.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0137 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0137 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0137 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0137 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0137 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0137 lpqOrder10Cert0137_semantic_valid) s

theorem lpqOrder10Cert0137_real_primal_bound (x : Fin lpqOrder10Cert0137.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0137 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0137 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0137 lpqOrder10Cert0137_valid x h

def lpqOrder10Cert0138 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 532,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 2, 1, 3, 1, 2, 0, 4, 4, 4, 6, 4, 1, 5, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 4, 6, 2, 2, 2, 0, 4, 5, 1, 3, 2, 4, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 5, 3, 0, 4, 2, 3, 5, 1, 1, 1, 1, 3, 4, 0, 2, 1, 3, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 8, 9, 0, 2, 0, 7, 1, 9, 9, 9, 8, 9, 1, 2, 0, 9, 7, 2, 8, 8, 8, 9, 0, 2, 2, 9, 7, 8, 3, 8, 8, 9, 0, 3, 3, 9, 7, 8, 8, 4, 8, 9, 0, 4, 4, 9, 7, 8, 8, 8, 5, 9, 0, 5, 2, 9, 7, 9, 9, 9, 8, 6, 0, 2, 6, 7, 7, 9, 9, 9, 8, 9, 7, 2, 0, 9, 7, 8, 8, 8, 8, 9, 0, 8, 2, 9, 7, 9, 9, 9, 8, 9, 0, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0138_valid : lpqSparseCertificateCheck lpqOrder10Cert0138 = true := by
  decide +kernel

theorem lpqOrder10Cert0138_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0138 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0138_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0138.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0138 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0138 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0138 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0138 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0138 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0138 lpqOrder10Cert0138_semantic_valid) s

theorem lpqOrder10Cert0138_real_primal_bound (x : Fin lpqOrder10Cert0138.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0138 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0138 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0138 lpqOrder10Cert0138_valid x h

def lpqOrder10Cert0139 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 533,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 2, 1, 3, 1, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 4, 2, 2, 2, 0, 4, 5, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 3, 3, 3, 5, 3, 0, 4, 2, 3, 3, 1, 1, 1, 1, 3, 4, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 8, 9, 0, 2, 0, 7, 1, 9, 9, 9, 8, 9, 1, 2, 1, 9, 9, 2, 8, 8, 8, 9, 0, 2, 2, 9, 9, 8, 3, 8, 8, 9, 0, 3, 3, 9, 9, 8, 8, 4, 8, 9, 0, 4, 4, 9, 9, 8, 8, 8, 5, 9, 0, 5, 2, 9, 9, 9, 9, 9, 8, 6, 0, 2, 6, 7, 7, 9, 9, 9, 8, 9, 7, 2, 0, 9, 9, 8, 8, 8, 8, 9, 0, 8, 2, 9, 9, 9, 9, 9, 8, 9, 0, 2, 9],
  demands := [(0, 5), (1, 5), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0139_valid : lpqSparseCertificateCheck lpqOrder10Cert0139 = true := by
  decide +kernel

theorem lpqOrder10Cert0139_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0139 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0139_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0139.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0139 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0139 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0139 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0139 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0139 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0139 lpqOrder10Cert0139_semantic_valid) s

theorem lpqOrder10Cert0139_real_primal_bound (x : Fin lpqOrder10Cert0139.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0139 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0139 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0139 lpqOrder10Cert0139_valid x h

def lpqOrder10Cert0140 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 535,
  edges := [(0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 4, 4, 4, 4, 4, 1, 5, 3, 2, 4, 0, 2, 2, 2, 2, 3, 1, 1, 2, 4, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 3, 5, 1, 1, 1, 1, 3, 4, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 0, 7, 1, 9, 9, 9, 9, 9, 1, 2, 0, 9, 7, 2, 8, 8, 8, 9, 0, 2, 2, 9, 7, 8, 3, 8, 8, 9, 0, 3, 3, 9, 7, 8, 8, 4, 8, 9, 0, 4, 4, 9, 7, 8, 8, 8, 5, 9, 0, 5, 5, 9, 7, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 0, 9, 7, 8, 8, 8, 8, 9, 0, 8, 2, 9, 7, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0140_valid : lpqSparseCertificateCheck lpqOrder10Cert0140 = true := by
  decide +kernel

theorem lpqOrder10Cert0140_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0140 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0140_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0140.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0140 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0140 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0140 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0140 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0140 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0140 lpqOrder10Cert0140_semantic_valid) s

theorem lpqOrder10Cert0140_real_primal_bound (x : Fin lpqOrder10Cert0140.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0140 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0140 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0140 lpqOrder10Cert0140_valid x h

def lpqOrder10Cert0141 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 536,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 3, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 3, 3, 1, 1, 1, 1, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 0, 7, 1, 9, 9, 9, 9, 9, 1, 2, 1, 9, 9, 2, 8, 8, 8, 9, 0, 2, 2, 9, 9, 8, 3, 8, 8, 9, 0, 3, 3, 9, 9, 8, 8, 4, 8, 9, 0, 4, 4, 9, 9, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 2, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 0, 9, 9, 8, 8, 8, 8, 9, 0, 8, 2, 9, 9, 9, 9, 9, 9, 9, 0, 2, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0141_valid : lpqSparseCertificateCheck lpqOrder10Cert0141 = true := by
  decide +kernel

theorem lpqOrder10Cert0141_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0141 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0141_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0141.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0141 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0141 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0141 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0141 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0141 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0141 lpqOrder10Cert0141_semantic_valid) s

theorem lpqOrder10Cert0141_real_primal_bound (x : Fin lpqOrder10Cert0141.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0141 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0141 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0141 lpqOrder10Cert0141_valid x h

def lpqOrder10Cert0142 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 538,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 5, 3, 1, 4, 2, 2, 0, 3, 3, 3, 5, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 5, 5, 2, 2, 2, 0, 4, 4, 1, 3, 3, 3, 2, 2, 2, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 4, 2, 0, 3, 1, 4, 4, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 7, 9, 9, 9, 8, 9, 0, 2, 7, 7, 1, 9, 9, 9, 8, 9, 1, 2, 7, 7, 7, 2, 8, 8, 8, 9, 9, 2, 2, 7, 7, 8, 3, 8, 8, 9, 9, 3, 3, 7, 7, 8, 8, 4, 8, 9, 9, 4, 4, 7, 7, 8, 8, 8, 5, 9, 9, 5, 2, 7, 7, 9, 9, 9, 8, 6, 9, 2, 6, 7, 7, 9, 9, 9, 8, 9, 7, 2, 7, 7, 7, 8, 8, 8, 8, 9, 9, 8, 2, 7, 7, 9, 9, 9, 8, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0142_valid : lpqSparseCertificateCheck lpqOrder10Cert0142 = true := by
  decide +kernel

theorem lpqOrder10Cert0142_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0142 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0142_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0142.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0142 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0142 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0142 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0142 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0142 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0142 lpqOrder10Cert0142_semantic_valid) s

theorem lpqOrder10Cert0142_real_primal_bound (x : Fin lpqOrder10Cert0142.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0142 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0142 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0142 lpqOrder10Cert0142_valid x h

def lpqOrder10Cert0143 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 539,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 4, 2, 2, 0, 3, 3, 3, 3, 3, 1, 4, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 4, 4, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 9, 0, 2, 7, 7, 1, 9, 9, 9, 9, 9, 1, 2, 7, 7, 7, 2, 8, 8, 8, 9, 9, 2, 2, 7, 7, 8, 3, 8, 8, 9, 9, 3, 3, 7, 7, 8, 8, 4, 8, 9, 9, 4, 4, 7, 7, 8, 8, 8, 5, 9, 9, 5, 5, 7, 7, 9, 9, 9, 9, 6, 9, 2, 6, 7, 7, 9, 9, 9, 9, 9, 7, 2, 7, 7, 7, 8, 8, 8, 8, 9, 9, 8, 2, 7, 7, 9, 9, 9, 9, 9, 9, 2, 9],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [(446, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0143_valid : lpqSparseCertificateCheck lpqOrder10Cert0143 = true := by
  decide +kernel

theorem lpqOrder10Cert0143_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0143 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0143_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0143.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0143 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0143 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0143 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0143 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0143 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0143 lpqOrder10Cert0143_semantic_valid) s

theorem lpqOrder10Cert0143_real_primal_bound (x : Fin lpqOrder10Cert0143.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0143 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0143 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0143 lpqOrder10Cert0143_valid x h

end Erdos23
