module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2592 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7059,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 3, 1, 3, 3, 3, 5, 0, 2, 4, 4, 2, 1, 1, 3, 3, 5, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 7, 0, 0, 2, 1, 0, 6, 1, 8, 8, 7, 0, 1, 2, 1, 0, 9, 8, 2, 7, 7, 0, 1, 2, 2, 2, 9, 8, 7, 3, 7, 0, 1, 3, 3, 3, 9, 8, 7, 7, 4, 0, 1, 4, 2, 2, 5, 6, 9, 9, 7, 5, 0, 2, 1, 0, 6, 6, 9, 9, 7, 0, 6, 2, 1, 0, 9, 8, 7, 7, 7, 0, 1, 7, 2, 2, 6, 8, 8, 8, 7, 0, 1, 2, 8, 2, 9, 6, 9, 9, 7, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2592_valid : lpqSparseCertificateCheck lpqOrder10Cert2592 = true := by
  decide +kernel

theorem lpqOrder10Cert2592_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2592 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2592_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2592.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2592 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2592 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2592 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2592 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2592 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2592 lpqOrder10Cert2592_semantic_valid) s

theorem lpqOrder10Cert2592_real_primal_bound (x : Fin lpqOrder10Cert2592.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2592 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2592 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2592 lpqOrder10Cert2592_valid x h

def lpqOrder10Cert2593 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7060,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 1, 1, 5, 3, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 6, 4, 2, 2, 0, 7, 5, 1, 3, 3, 1, 3, 5, 5, 7, 0, 2, 6, 4, 4, 1, 1, 3, 3, 5, 2, 0, 4, 2, 2, 5, 3, 1, 1, 1, 6, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 0, 2, 1, 1, 6, 1, 8, 8, 7, 0, 1, 2, 1, 1, 6, 8, 2, 7, 7, 0, 1, 2, 2, 2, 6, 8, 7, 3, 7, 0, 1, 3, 3, 3, 6, 8, 7, 7, 4, 0, 1, 4, 2, 2, 5, 6, 8, 8, 7, 5, 0, 2, 1, 1, 6, 6, 8, 8, 7, 0, 6, 2, 1, 1, 6, 8, 7, 7, 7, 0, 1, 7, 2, 2, 6, 8, 8, 8, 7, 0, 1, 2, 8, 1, 6, 9, 9, 9, 7, 0, 1, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2593_valid : lpqSparseCertificateCheck lpqOrder10Cert2593 = true := by
  decide +kernel

theorem lpqOrder10Cert2593_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2593 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2593_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2593.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2593 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2593 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2593 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2593 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2593 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2593 lpqOrder10Cert2593_semantic_valid) s

theorem lpqOrder10Cert2593_real_primal_bound (x : Fin lpqOrder10Cert2593.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2593 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2593 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2593 lpqOrder10Cert2593_valid x h

def lpqOrder10Cert2594 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7061,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 2, 6, 1, 7, 7, 9, 0, 1, 1, 1, 2, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 3, 3, 8, 7, 9, 9, 4, 0, 1, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 2, 6, 6, 8, 8, 9, 0, 6, 1, 0, 2, 6, 7, 7, 7, 9, 0, 1, 7, 1, 2, 8, 8, 8, 8, 9, 0, 0, 1, 8, 2, 8, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2594_valid : lpqSparseCertificateCheck lpqOrder10Cert2594 = true := by
  decide +kernel

theorem lpqOrder10Cert2594_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2594 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2594_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2594.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2594 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2594 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2594 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2594 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2594 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2594 lpqOrder10Cert2594_semantic_valid) s

theorem lpqOrder10Cert2594_real_primal_bound (x : Fin lpqOrder10Cert2594.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2594 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2594 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2594 lpqOrder10Cert2594_valid x h

def lpqOrder10Cert2595 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7062,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 1, 0, 2, 6, 1, 7, 7, 8, 0, 1, 1, 1, 2, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 6, 8, 7, 8, 5, 0, 1, 0, 2, 6, 6, 8, 7, 8, 0, 6, 1, 0, 2, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 8, 7, 8, 0, 0, 1, 8, 2, 8, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 3), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2595_valid : lpqSparseCertificateCheck lpqOrder10Cert2595 = true := by
  decide +kernel

theorem lpqOrder10Cert2595_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2595 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2595_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2595.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2595 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2595 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2595 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2595 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2595 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2595 lpqOrder10Cert2595_semantic_valid) s

theorem lpqOrder10Cert2595_real_primal_bound (x : Fin lpqOrder10Cert2595.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2595 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2595 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2595 lpqOrder10Cert2595_valid x h

def lpqOrder10Cert2596 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7063,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 2, 6, 1, 7, 7, 8, 0, 1, 1, 0, 2, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 2, 6, 6, 8, 8, 8, 0, 6, 1, 0, 2, 6, 7, 7, 7, 8, 0, 1, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 8, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2596_valid : lpqSparseCertificateCheck lpqOrder10Cert2596 = true := by
  decide +kernel

theorem lpqOrder10Cert2596_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2596 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2596_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2596.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2596 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2596 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2596 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2596 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2596 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2596 lpqOrder10Cert2596_semantic_valid) s

theorem lpqOrder10Cert2596_real_primal_bound (x : Fin lpqOrder10Cert2596.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2596 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2596 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2596 lpqOrder10Cert2596_valid x h

def lpqOrder10Cert2597 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7064,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 6, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 6, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 1, 1, 2, 6, 1, 7, 7, 8, 0, 1, 1, 1, 2, 6, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 8, 0, 1, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 7, 8, 5, 0, 1, 1, 2, 6, 6, 7, 7, 8, 0, 6, 1, 1, 2, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 6, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2597_valid : lpqSparseCertificateCheck lpqOrder10Cert2597 = true := by
  decide +kernel

theorem lpqOrder10Cert2597_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2597 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2597_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2597.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2597 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2597 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2597 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2597 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2597 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2597 lpqOrder10Cert2597_semantic_valid) s

theorem lpqOrder10Cert2597_real_primal_bound (x : Fin lpqOrder10Cert2597.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2597 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2597 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2597 lpqOrder10Cert2597_valid x h

def lpqOrder10Cert2598 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7065,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 2, 6, 1, 7, 7, 8, 0, 1, 1, 1, 2, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 2, 6, 6, 8, 8, 8, 0, 6, 1, 0, 2, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 2, 8, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2598_valid : lpqSparseCertificateCheck lpqOrder10Cert2598 = true := by
  decide +kernel

theorem lpqOrder10Cert2598_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2598 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2598_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2598.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2598 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2598 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2598 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2598 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2598 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2598 lpqOrder10Cert2598_semantic_valid) s

theorem lpqOrder10Cert2598_real_primal_bound (x : Fin lpqOrder10Cert2598.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2598 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2598 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2598 lpqOrder10Cert2598_valid x h

def lpqOrder10Cert2599 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7076,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 0, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 0, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2599_valid : lpqSparseCertificateCheck lpqOrder10Cert2599 = true := by
  decide +kernel

theorem lpqOrder10Cert2599_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2599 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2599_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2599.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2599 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2599 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2599 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2599 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2599 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2599 lpqOrder10Cert2599_semantic_valid) s

theorem lpqOrder10Cert2599_real_primal_bound (x : Fin lpqOrder10Cert2599.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2599 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2599 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2599 lpqOrder10Cert2599_valid x h

def lpqOrder10Cert2600 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7077,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 0, 0, 2, 6, 1, 7, 7, 8, 0, 1, 1, 1, 2, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 7, 8, 5, 0, 0, 0, 2, 6, 6, 7, 7, 8, 0, 6, 0, 0, 2, 7, 7, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 7, 7, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2600_valid : lpqSparseCertificateCheck lpqOrder10Cert2600 = true := by
  decide +kernel

theorem lpqOrder10Cert2600_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2600 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2600_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2600.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2600 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2600 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2600 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2600 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2600 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2600 lpqOrder10Cert2600_semantic_valid) s

theorem lpqOrder10Cert2600_real_primal_bound (x : Fin lpqOrder10Cert2600.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2600 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2600 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2600 lpqOrder10Cert2600_valid x h

def lpqOrder10Cert2601 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7082,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 0, 2, 0, 2, 6, 1, 8, 8, 7, 0, 1, 2, 1, 2, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 6, 8, 8, 7, 5, 0, 2, 0, 2, 6, 6, 8, 8, 7, 0, 6, 2, 0, 2, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 7, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2601_valid : lpqSparseCertificateCheck lpqOrder10Cert2601 = true := by
  decide +kernel

theorem lpqOrder10Cert2601_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2601 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2601_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2601.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2601 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2601 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2601 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2601 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2601 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2601 lpqOrder10Cert2601_semantic_valid) s

theorem lpqOrder10Cert2601_real_primal_bound (x : Fin lpqOrder10Cert2601.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2601 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2601 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2601 lpqOrder10Cert2601_valid x h

def lpqOrder10Cert2602 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7084,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 4, 4, 3, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 5, 1, 1, 1, 4, 4, 0, 2, 2, 3, 5, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 0, 6, 1, 9, 9, 9, 0, 1, 2, 2, 0, 9, 6, 2, 7, 7, 0, 0, 2, 2, 2, 9, 6, 7, 3, 7, 0, 0, 3, 3, 3, 9, 6, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 6, 7, 7, 7, 0, 0, 7, 2, 2, 9, 6, 8, 8, 8, 0, 0, 2, 8, 2, 9, 6, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2602_valid : lpqSparseCertificateCheck lpqOrder10Cert2602 = true := by
  decide +kernel

theorem lpqOrder10Cert2602_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2602 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2602_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2602.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2602 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2602 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2602 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2602 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2602 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2602 lpqOrder10Cert2602_semantic_valid) s

theorem lpqOrder10Cert2602_real_primal_bound (x : Fin lpqOrder10Cert2602.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2602 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2602 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2602 lpqOrder10Cert2602_valid x h

def lpqOrder10Cert2603 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7085,
  edges := [(0, 5), (0, 6), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 5, 3, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 5, 5, 5, 0, 2, 6, 6, 4, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 5, 3, 1, 1, 1, 6, 4, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 1, 6, 1, 9, 9, 9, 0, 1, 2, 2, 1, 6, 9, 2, 7, 7, 0, 1, 2, 2, 2, 6, 9, 7, 3, 7, 0, 1, 3, 3, 3, 6, 9, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 1, 6, 6, 9, 9, 9, 0, 6, 2, 2, 1, 6, 9, 7, 7, 7, 0, 1, 7, 2, 2, 6, 9, 8, 8, 8, 0, 1, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2603_valid : lpqSparseCertificateCheck lpqOrder10Cert2603 = true := by
  decide +kernel

theorem lpqOrder10Cert2603_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2603 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2603_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2603.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2603 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2603 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2603 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2603 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2603 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2603 lpqOrder10Cert2603_semantic_valid) s

theorem lpqOrder10Cert2603_real_primal_bound (x : Fin lpqOrder10Cert2603.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2603 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2603 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2603 lpqOrder10Cert2603_valid x h

def lpqOrder10Cert2604 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7086,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 0, 6, 1, 9, 9, 9, 0, 1, 2, 2, 1, 9, 9, 2, 7, 7, 0, 0, 2, 2, 2, 9, 9, 7, 3, 7, 0, 0, 3, 3, 3, 9, 9, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 9, 7, 7, 7, 0, 0, 7, 2, 2, 9, 9, 8, 8, 8, 0, 0, 2, 8, 2, 9, 9, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2604_valid : lpqSparseCertificateCheck lpqOrder10Cert2604 = true := by
  decide +kernel

theorem lpqOrder10Cert2604_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2604 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2604_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2604.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2604 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2604 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2604 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2604 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2604 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2604 lpqOrder10Cert2604_semantic_valid) s

theorem lpqOrder10Cert2604_real_primal_bound (x : Fin lpqOrder10Cert2604.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2604 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2604 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2604 lpqOrder10Cert2604_valid x h

def lpqOrder10Cert2605 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7089,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 1, 0, 0, 7, 7, 2, 8, 8, 8, 0, 2, 0, 0, 8, 6, 7, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2605_valid : lpqSparseCertificateCheck lpqOrder10Cert2605 = true := by
  decide +kernel

theorem lpqOrder10Cert2605_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2605 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2605_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2605.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2605 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2605 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2605 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2605 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2605 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2605 lpqOrder10Cert2605_semantic_valid) s

theorem lpqOrder10Cert2605_real_primal_bound (x : Fin lpqOrder10Cert2605.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2605 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2605 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2605 lpqOrder10Cert2605_valid x h

def lpqOrder10Cert2606 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7091,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 7, 0, 0, 2, 2, 2, 8, 9, 7, 3, 7, 0, 0, 3, 3, 3, 8, 9, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 9, 7, 7, 7, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2606_valid : lpqSparseCertificateCheck lpqOrder10Cert2606 = true := by
  decide +kernel

theorem lpqOrder10Cert2606_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2606 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2606_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2606.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2606 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2606 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2606 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2606 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2606 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2606 lpqOrder10Cert2606_semantic_valid) s

theorem lpqOrder10Cert2606_real_primal_bound (x : Fin lpqOrder10Cert2606.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2606 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2606 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2606 lpqOrder10Cert2606_valid x h

def lpqOrder10Cert2607 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7096,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 1, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 9, 7, 7, 4, 0, 1, 4, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 1, 6, 6, 8, 8, 9, 0, 6, 2, 0, 1, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 1, 6, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2607_valid : lpqSparseCertificateCheck lpqOrder10Cert2607 = true := by
  decide +kernel

theorem lpqOrder10Cert2607_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2607 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2607_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2607.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2607 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2607 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2607 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2607 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2607 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2607 lpqOrder10Cert2607_semantic_valid) s

theorem lpqOrder10Cert2607_real_primal_bound (x : Fin lpqOrder10Cert2607.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2607 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2607 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2607 lpqOrder10Cert2607_valid x h

def lpqOrder10Cert2608 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7097,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 1, 6, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 7, 0, 0, 2, 2, 2, 8, 9, 7, 3, 7, 0, 0, 3, 3, 3, 8, 9, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 1, 6, 6, 8, 8, 8, 0, 6, 2, 0, 1, 8, 9, 7, 7, 7, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2608_valid : lpqSparseCertificateCheck lpqOrder10Cert2608 = true := by
  decide +kernel

theorem lpqOrder10Cert2608_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2608 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2608_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2608.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2608 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2608 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2608 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2608 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2608 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2608 lpqOrder10Cert2608_semantic_valid) s

theorem lpqOrder10Cert2608_real_primal_bound (x : Fin lpqOrder10Cert2608.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2608 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2608 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2608 lpqOrder10Cert2608_valid x h

def lpqOrder10Cert2609 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7098,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 5, 5, 5, 0, 2, 6, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 5, 3, 1, 1, 1, 6, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 1, 1, 6, 1, 8, 8, 8, 0, 1, 2, 1, 1, 6, 8, 2, 7, 7, 0, 1, 2, 2, 2, 6, 8, 7, 3, 7, 0, 1, 3, 3, 3, 6, 8, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 1, 1, 6, 6, 8, 8, 8, 0, 6, 2, 1, 1, 6, 8, 7, 7, 7, 0, 1, 7, 2, 2, 6, 8, 8, 8, 8, 0, 1, 2, 8, 1, 6, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2609_valid : lpqSparseCertificateCheck lpqOrder10Cert2609 = true := by
  decide +kernel

theorem lpqOrder10Cert2609_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2609 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2609_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2609.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2609 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2609 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2609 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2609 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2609 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2609 lpqOrder10Cert2609_semantic_valid) s

theorem lpqOrder10Cert2609_real_primal_bound (x : Fin lpqOrder10Cert2609.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2609 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2609 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2609 lpqOrder10Cert2609_valid x h

def lpqOrder10Cert2610 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7099,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 1, 0, 6, 1, 8, 8, 8, 0, 1, 2, 1, 1, 9, 8, 2, 7, 7, 0, 1, 2, 2, 2, 9, 8, 7, 3, 7, 0, 1, 3, 3, 3, 9, 8, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 1, 0, 6, 6, 9, 9, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 7, 0, 1, 7, 2, 2, 6, 8, 8, 8, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 2, 1, 9],
  demands := [(5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2610_valid : lpqSparseCertificateCheck lpqOrder10Cert2610 = true := by
  decide +kernel

theorem lpqOrder10Cert2610_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2610 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2610_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2610.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2610 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2610 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2610 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2610 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2610 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2610 lpqOrder10Cert2610_semantic_valid) s

theorem lpqOrder10Cert2610_real_primal_bound (x : Fin lpqOrder10Cert2610.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2610 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2610 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2610 lpqOrder10Cert2610_valid x h

def lpqOrder10Cert2611 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7106,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 8, 8, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2611_valid : lpqSparseCertificateCheck lpqOrder10Cert2611 = true := by
  decide +kernel

theorem lpqOrder10Cert2611_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2611 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2611_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2611.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2611 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2611 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2611 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2611 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2611 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2611 lpqOrder10Cert2611_semantic_valid) s

theorem lpqOrder10Cert2611_real_primal_bound (x : Fin lpqOrder10Cert2611.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2611 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2611 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2611 lpqOrder10Cert2611_valid x h

def lpqOrder10Cert2612 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7128,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 0, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2612_valid : lpqSparseCertificateCheck lpqOrder10Cert2612 = true := by
  decide +kernel

theorem lpqOrder10Cert2612_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2612 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2612_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2612.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2612 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2612 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2612 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2612 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2612 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2612 lpqOrder10Cert2612_semantic_valid) s

theorem lpqOrder10Cert2612_real_primal_bound (x : Fin lpqOrder10Cert2612.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2612 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2612 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2612 lpqOrder10Cert2612_valid x h

def lpqOrder10Cert2613 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7131,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 0, 0, 6, 1, 8, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 6, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2613_valid : lpqSparseCertificateCheck lpqOrder10Cert2613 = true := by
  decide +kernel

theorem lpqOrder10Cert2613_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2613 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2613_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2613.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2613 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2613 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2613 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2613 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2613 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2613 lpqOrder10Cert2613_semantic_valid) s

theorem lpqOrder10Cert2613_real_primal_bound (x : Fin lpqOrder10Cert2613.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2613 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2613 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2613 lpqOrder10Cert2613_valid x h

def lpqOrder10Cert2614 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7134,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 1, 1, 6, 1, 8, 8, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 7, 7, 7, 5, 0, 0, 1, 1, 6, 6, 7, 7, 7, 0, 6, 0, 1, 1, 7, 6, 7, 7, 7, 0, 0, 7, 2, 2, 6, 8, 8, 8, 8, 0, 1, 2, 8, 1, 6, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2614_valid : lpqSparseCertificateCheck lpqOrder10Cert2614 = true := by
  decide +kernel

theorem lpqOrder10Cert2614_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2614 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2614_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2614.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2614 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2614 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2614 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2614 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2614 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2614 lpqOrder10Cert2614_semantic_valid) s

theorem lpqOrder10Cert2614_real_primal_bound (x : Fin lpqOrder10Cert2614.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2614 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2614 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2614 lpqOrder10Cert2614_valid x h

def lpqOrder10Cert2615 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7135,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 1, 0, 6, 1, 8, 8, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 7, 7, 7, 5, 0, 0, 1, 0, 6, 6, 7, 7, 7, 0, 6, 0, 1, 0, 7, 6, 7, 7, 7, 0, 0, 7, 2, 0, 6, 8, 8, 8, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2615_valid : lpqSparseCertificateCheck lpqOrder10Cert2615 = true := by
  decide +kernel

theorem lpqOrder10Cert2615_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2615 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2615_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2615.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2615 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2615 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2615 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2615 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2615 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2615 lpqOrder10Cert2615_semantic_valid) s

theorem lpqOrder10Cert2615_real_primal_bound (x : Fin lpqOrder10Cert2615.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2615 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2615 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2615 lpqOrder10Cert2615_valid x h

def lpqOrder10Cert2616 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7166,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 0, 0, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 7, 8, 5, 0, 0, 0, 1, 6, 6, 7, 7, 8, 0, 6, 0, 0, 1, 7, 7, 7, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2616_valid : lpqSparseCertificateCheck lpqOrder10Cert2616 = true := by
  decide +kernel

theorem lpqOrder10Cert2616_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2616 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2616_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2616.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2616 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2616 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2616 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2616 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2616 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2616 lpqOrder10Cert2616_semantic_valid) s

theorem lpqOrder10Cert2616_real_primal_bound (x : Fin lpqOrder10Cert2616.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2616 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2616 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2616 lpqOrder10Cert2616_valid x h

def lpqOrder10Cert2617 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7169,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 1, 1, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 1, 9, 7, 2, 7, 7, 0, 1, 2, 2, 2, 9, 7, 7, 3, 7, 0, 1, 3, 3, 3, 9, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 9, 9, 9, 5, 0, 1, 1, 0, 6, 6, 9, 9, 9, 0, 6, 1, 1, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [(5, 7), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2617_valid : lpqSparseCertificateCheck lpqOrder10Cert2617 = true := by
  decide +kernel

theorem lpqOrder10Cert2617_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2617 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2617_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2617.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2617 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2617 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2617 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2617 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2617 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2617 lpqOrder10Cert2617_semantic_valid) s

theorem lpqOrder10Cert2617_real_primal_bound (x : Fin lpqOrder10Cert2617.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2617 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2617 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2617 lpqOrder10Cert2617_valid x h

def lpqOrder10Cert2618 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7174,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 1, 8, 7, 2, 7, 7, 0, 1, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2618_valid : lpqSparseCertificateCheck lpqOrder10Cert2618 = true := by
  decide +kernel

theorem lpqOrder10Cert2618_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2618 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2618_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2618.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2618 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2618 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2618 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2618 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2618 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2618 lpqOrder10Cert2618_semantic_valid) s

theorem lpqOrder10Cert2618_real_primal_bound (x : Fin lpqOrder10Cert2618.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2618 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2618 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2618 lpqOrder10Cert2618_valid x h

def lpqOrder10Cert2619 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7276,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 4, 4, 2, 3, 1, 5, 3, 1, 2, 4, 0, 2, 4, 3, 5, 1, 1, 3, 2, 4, 2, 0, 4, 3, 5, 1, 1, 3, 2, 2, 4, 4, 0, 3, 3, 5, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 5, 5, 3, 4, 0, 6, 4, 2, 3, 5, 1, 1, 5, 4, 6, 0, 2, 4, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 2, 0, 0, 9, 1, 8, 8, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 1, 2, 2, 0, 8, 9, 7, 3, 9, 0, 1, 3, 3, 0, 9, 9, 8, 8, 4, 0, 1, 2, 0, 4, 5, 9, 8, 8, 9, 5, 1, 2, 0, 0, 9, 6, 8, 8, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 9, 0, 1, 7, 2, 0, 8, 9, 8, 8, 9, 0, 1, 2, 8, 0, 9, 9, 8, 8, 9, 0, 1, 2, 0, 9],
  demands := [(1, 2), (1, 3), (2, 4), (3, 4), (5, 6), (5, 7), (6, 7), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (32, ((24 : ℚ) / (1 : ℚ))), (198, ((49 : ℚ) / (2 : ℚ))), (297, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2619_valid : lpqSparseCertificateCheck lpqOrder10Cert2619 = true := by
  decide +kernel

theorem lpqOrder10Cert2619_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2619 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2619_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2619.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2619 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2619 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2619 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2619 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2619 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2619 lpqOrder10Cert2619_semantic_valid) s

theorem lpqOrder10Cert2619_real_primal_bound (x : Fin lpqOrder10Cert2619.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2619 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2619 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2619 lpqOrder10Cert2619_valid x h

def lpqOrder10Cert2620 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7278,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 4, 4, 3, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 3, 5, 1, 1, 3, 4, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 0, 6, 1, 9, 9, 9, 0, 1, 2, 2, 0, 9, 6, 2, 7, 9, 0, 0, 2, 2, 2, 9, 6, 7, 3, 9, 0, 0, 3, 3, 3, 9, 6, 9, 9, 4, 0, 0, 2, 2, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 6, 7, 7, 9, 0, 0, 7, 2, 2, 9, 6, 8, 8, 9, 0, 0, 2, 8, 2, 9, 6, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2620_valid : lpqSparseCertificateCheck lpqOrder10Cert2620 = true := by
  decide +kernel

theorem lpqOrder10Cert2620_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2620 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2620_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2620.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2620 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2620 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2620 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2620 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2620 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2620 lpqOrder10Cert2620_semantic_valid) s

theorem lpqOrder10Cert2620_real_primal_bound (x : Fin lpqOrder10Cert2620.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2620 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2620 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2620 lpqOrder10Cert2620_valid x h

def lpqOrder10Cert2621 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7280,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 5, 3, 2, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 0, 0, 2, 2, 0, 6, 1, 9, 7, 9, 0, 1, 2, 2, 1, 9, 9, 2, 7, 9, 0, 0, 2, 2, 2, 9, 9, 7, 3, 9, 0, 0, 3, 3, 2, 9, 9, 9, 7, 4, 0, 0, 2, 2, 4, 5, 6, 9, 7, 9, 5, 0, 2, 2, 0, 6, 6, 9, 7, 9, 0, 6, 2, 2, 0, 9, 9, 7, 7, 9, 0, 0, 7, 2, 2, 9, 9, 8, 8, 9, 0, 0, 2, 8, 2, 9, 9, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2621_valid : lpqSparseCertificateCheck lpqOrder10Cert2621 = true := by
  decide +kernel

theorem lpqOrder10Cert2621_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2621 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2621_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2621.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2621 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2621 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2621 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2621 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2621 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2621 lpqOrder10Cert2621_semantic_valid) s

theorem lpqOrder10Cert2621_real_primal_bound (x : Fin lpqOrder10Cert2621.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2621 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2621 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2621 lpqOrder10Cert2621_valid x h

def lpqOrder10Cert2622 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7281,
  edges := [(0, 5), (0, 6), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 5, 3, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 5, 5, 5, 0, 2, 6, 6, 4, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 5, 3, 1, 1, 3, 6, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 1, 6, 1, 9, 9, 9, 0, 1, 2, 2, 1, 6, 9, 2, 7, 9, 0, 1, 2, 2, 2, 6, 9, 7, 3, 9, 0, 1, 3, 3, 3, 6, 9, 9, 9, 4, 0, 1, 2, 2, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 1, 6, 6, 9, 9, 9, 0, 6, 2, 2, 1, 6, 9, 7, 7, 9, 0, 1, 7, 2, 2, 6, 9, 8, 8, 9, 0, 1, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2622_valid : lpqSparseCertificateCheck lpqOrder10Cert2622 = true := by
  decide +kernel

theorem lpqOrder10Cert2622_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2622 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2622_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2622.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2622 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2622 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2622 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2622 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2622 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2622 lpqOrder10Cert2622_semantic_valid) s

theorem lpqOrder10Cert2622_real_primal_bound (x : Fin lpqOrder10Cert2622.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2622 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2622 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2622 lpqOrder10Cert2622_valid x h

def lpqOrder10Cert2623 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7282,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 0, 6, 1, 9, 9, 9, 0, 1, 2, 2, 1, 9, 9, 2, 7, 9, 0, 0, 2, 2, 2, 9, 9, 7, 3, 9, 0, 0, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 2, 2, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 9, 7, 7, 9, 0, 0, 7, 2, 2, 9, 9, 8, 8, 9, 0, 0, 2, 8, 2, 9, 9, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2623_valid : lpqSparseCertificateCheck lpqOrder10Cert2623 = true := by
  decide +kernel

theorem lpqOrder10Cert2623_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2623 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2623_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2623.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2623 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2623 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2623 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2623 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2623 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2623 lpqOrder10Cert2623_semantic_valid) s

theorem lpqOrder10Cert2623_real_primal_bound (x : Fin lpqOrder10Cert2623.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2623 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2623 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2623 lpqOrder10Cert2623_valid x h

def lpqOrder10Cert2624 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7289,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 4, 3, 3, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 1, 2, 0, 0, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 3), (2, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2624_valid : lpqSparseCertificateCheck lpqOrder10Cert2624 = true := by
  decide +kernel

theorem lpqOrder10Cert2624_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2624 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2624_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2624.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2624 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2624 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2624 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2624 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2624 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2624 lpqOrder10Cert2624_semantic_valid) s

theorem lpqOrder10Cert2624_real_primal_bound (x : Fin lpqOrder10Cert2624.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2624 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2624 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2624 lpqOrder10Cert2624_valid x h

def lpqOrder10Cert2625 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7290,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 8, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 1, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 8, 9, 0, 6, 1, 1, 1, 8, 7, 7, 8, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2625_valid : lpqSparseCertificateCheck lpqOrder10Cert2625 = true := by
  decide +kernel

theorem lpqOrder10Cert2625_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2625 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2625_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2625.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2625 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2625 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2625 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2625 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2625 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2625 lpqOrder10Cert2625_semantic_valid) s

theorem lpqOrder10Cert2625_real_primal_bound (x : Fin lpqOrder10Cert2625.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2625 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2625 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2625 lpqOrder10Cert2625_valid x h

def lpqOrder10Cert2626 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7298,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 8, 8, 9, 0, 9, 9, 0, 5, 8, 1, 6, 8, 9, 9, 1, 1, 1, 6, 8, 6, 2, 8, 9, 9, 2, 2, 2, 6, 8, 8, 8, 3, 9, 0, 1, 1, 3, 5, 5, 6, 6, 8, 4, 9, 9, 9, 0, 4, 5, 8, 8, 8, 9, 5, 9, 9, 0, 5, 8, 6, 6, 8, 9, 9, 6, 1, 1, 6, 8, 7, 7, 8, 9, 9, 1, 7, 1, 7, 8, 8, 8, 8, 9, 0, 1, 1, 8, 5, 5, 6, 6, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2626_valid : lpqSparseCertificateCheck lpqOrder10Cert2626 = true := by
  decide +kernel

theorem lpqOrder10Cert2626_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2626 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2626_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2626.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2626 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2626 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2626 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2626 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2626 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2626 lpqOrder10Cert2626_semantic_valid) s

theorem lpqOrder10Cert2626_real_primal_bound (x : Fin lpqOrder10Cert2626.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2626 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2626 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2626 lpqOrder10Cert2626_valid x h

def lpqOrder10Cert2627 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7300,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 8, 9, 0, 9, 9, 0, 5, 8, 1, 6, 8, 9, 9, 1, 1, 1, 6, 8, 6, 2, 8, 9, 9, 2, 2, 2, 6, 8, 8, 8, 3, 9, 0, 1, 1, 3, 8, 5, 6, 6, 8, 4, 9, 9, 9, 9, 4, 5, 8, 8, 8, 9, 5, 9, 9, 0, 5, 8, 6, 6, 8, 9, 9, 6, 1, 1, 6, 8, 7, 7, 8, 9, 9, 1, 7, 1, 7, 8, 8, 8, 8, 9, 0, 1, 1, 8, 8, 5, 6, 6, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2627_valid : lpqSparseCertificateCheck lpqOrder10Cert2627 = true := by
  decide +kernel

theorem lpqOrder10Cert2627_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2627 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2627_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2627.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2627 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2627 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2627 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2627 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2627 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2627 lpqOrder10Cert2627_semantic_valid) s

theorem lpqOrder10Cert2627_real_primal_bound (x : Fin lpqOrder10Cert2627.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2627 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2627 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2627 lpqOrder10Cert2627_valid x h

def lpqOrder10Cert2628 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7304,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0, 5, 5, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 3, 1, 1, 3, 5, 4, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 3, 8, 1, 6, 8, 9, 0, 1, 1, 1, 3, 8, 6, 2, 8, 9, 0, 2, 2, 2, 3, 8, 8, 8, 3, 9, 0, 1, 1, 3, 3, 8, 8, 8, 9, 4, 0, 1, 1, 3, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 3, 8, 6, 6, 8, 9, 0, 6, 1, 1, 3, 8, 7, 7, 8, 9, 0, 1, 7, 1, 3, 8, 8, 8, 8, 9, 0, 1, 1, 8, 3, 8, 8, 8, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2628_valid : lpqSparseCertificateCheck lpqOrder10Cert2628 = true := by
  decide +kernel

theorem lpqOrder10Cert2628_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2628 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2628_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2628.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2628 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2628 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2628 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2628 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2628 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2628 lpqOrder10Cert2628_semantic_valid) s

theorem lpqOrder10Cert2628_real_primal_bound (x : Fin lpqOrder10Cert2628.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2628 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2628 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2628 lpqOrder10Cert2628_valid x h

def lpqOrder10Cert2629 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7308,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 4, 4, 5, 1, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 5, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 8, 8, 0, 1, 1, 1, 3, 8, 6, 2, 8, 8, 0, 2, 2, 1, 3, 8, 8, 6, 3, 8, 0, 1, 1, 3, 3, 8, 8, 6, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 8, 8, 0, 6, 1, 1, 3, 8, 7, 7, 8, 8, 0, 1, 7, 1, 3, 8, 8, 6, 8, 8, 0, 1, 1, 8, 3, 8, 8, 6, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2629_valid : lpqSparseCertificateCheck lpqOrder10Cert2629 = true := by
  decide +kernel

theorem lpqOrder10Cert2629_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2629 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2629_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2629.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2629 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2629 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2629 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2629 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2629 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2629 lpqOrder10Cert2629_semantic_valid) s

theorem lpqOrder10Cert2629_real_primal_bound (x : Fin lpqOrder10Cert2629.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2629 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2629 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2629 lpqOrder10Cert2629_valid x h

def lpqOrder10Cert2630 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7310,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 8, 8, 0, 1, 1, 1, 3, 8, 6, 2, 8, 8, 0, 2, 2, 2, 3, 8, 8, 8, 3, 8, 0, 1, 1, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 8, 8, 0, 6, 1, 1, 3, 8, 7, 7, 8, 8, 0, 1, 7, 1, 3, 8, 8, 8, 8, 8, 0, 1, 1, 8, 3, 8, 8, 8, 9, 9, 0, 1, 1, 3, 9],
  demands := [(5, 6), (5, 7), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (99, ((25 : ℚ) / (2 : ℚ))), (256, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2630_valid : lpqSparseCertificateCheck lpqOrder10Cert2630 = true := by
  decide +kernel

theorem lpqOrder10Cert2630_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2630 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2630_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2630.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2630 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2630 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2630 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2630 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2630 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2630 lpqOrder10Cert2630_semantic_valid) s

theorem lpqOrder10Cert2630_real_primal_bound (x : Fin lpqOrder10Cert2630.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2630 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2630 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2630 lpqOrder10Cert2630_valid x h

def lpqOrder10Cert2631 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7311,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 3, 1, 3, 2, 0, 2, 4, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 4, 4, 2, 4, 0, 2, 5, 3, 3, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 4, 2, 4, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 9, 9, 0, 2, 0, 2, 6, 1, 8, 7, 9, 9, 1, 2, 1, 2, 8, 8, 2, 7, 9, 9, 0, 2, 2, 2, 8, 8, 7, 3, 9, 9, 0, 3, 2, 2, 8, 8, 9, 7, 4, 9, 0, 2, 2, 4, 8, 8, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 8, 7, 9, 9, 6, 2, 0, 2, 8, 8, 7, 7, 9, 9, 0, 7, 2, 2, 8, 8, 8, 7, 9, 9, 0, 2, 8, 2, 8, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (350, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2631_valid : lpqSparseCertificateCheck lpqOrder10Cert2631 = true := by
  decide +kernel

theorem lpqOrder10Cert2631_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2631 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2631_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2631.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2631 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2631 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2631 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2631 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2631 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2631 lpqOrder10Cert2631_semantic_valid) s

theorem lpqOrder10Cert2631_real_primal_bound (x : Fin lpqOrder10Cert2631.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2631 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2631 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2631 lpqOrder10Cert2631_valid x h

def lpqOrder10Cert2632 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7313,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 3, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 2, 3, 3, 3, 0, 2, 4, 4, 4, 2, 1, 3, 3, 3, 2, 0, 4, 4, 4, 2, 1, 1, 3, 3, 4, 4, 0, 4, 4, 2, 3, 3, 1, 1, 4, 4, 4, 0, 2, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 3, 3, 3, 1, 0],
  parents := [0, 8, 8, 9, 9, 0, 1, 1, 0, 8, 8, 1, 6, 9, 9, 0, 1, 1, 1, 8, 8, 6, 2, 9, 9, 0, 2, 2, 2, 8, 8, 8, 8, 3, 9, 0, 1, 1, 9, 3, 8, 8, 8, 9, 4, 0, 1, 1, 9, 4, 5, 8, 8, 9, 9, 5, 1, 1, 0, 8, 8, 6, 6, 9, 9, 0, 6, 1, 1, 8, 8, 7, 7, 9, 9, 0, 1, 7, 1, 8, 8, 8, 8, 9, 9, 0, 1, 1, 8, 8, 8, 8, 8, 9, 9, 0, 1, 1, 9, 9],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2632_valid : lpqSparseCertificateCheck lpqOrder10Cert2632 = true := by
  decide +kernel

theorem lpqOrder10Cert2632_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2632 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2632_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2632.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2632 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2632 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2632 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2632 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2632 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2632 lpqOrder10Cert2632_semantic_valid) s

theorem lpqOrder10Cert2632_real_primal_bound (x : Fin lpqOrder10Cert2632.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2632 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2632 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2632 lpqOrder10Cert2632_valid x h

def lpqOrder10Cert2633 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7314,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 2, 1, 2, 0, 4, 4, 3, 3, 1, 3, 2, 3, 2, 4, 0, 2, 5, 5, 3, 1, 4, 1, 2, 4, 2, 0, 5, 5, 3, 1, 4, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 4, 3, 3, 5, 5, 2, 0, 2, 4, 1, 4, 1, 1, 3, 3, 2, 2, 0, 2, 1, 2, 1, 3, 1, 1, 4, 4, 2, 0, 3, 2, 2, 2, 4, 4, 1, 1, 1, 3, 0, 3, 1, 3, 1, 1, 4, 4, 2, 2, 3, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 6, 0, 6, 1, 7, 7, 8, 8, 1, 0, 6, 0, 7, 6, 2, 7, 8, 8, 0, 2, 6, 2, 7, 6, 7, 3, 8, 8, 0, 3, 6, 3, 6, 6, 7, 7, 4, 8, 8, 0, 4, 0, 6, 6, 7, 7, 8, 5, 8, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 6, 0, 7, 6, 7, 7, 8, 8, 0, 7, 6, 0, 6, 6, 7, 7, 8, 8, 8, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 6, 9],
  demands := [(1, 2), (1, 3), (2, 8), (3, 8), (4, 7), (4, 9), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2633_valid : lpqSparseCertificateCheck lpqOrder10Cert2633 = true := by
  decide +kernel

theorem lpqOrder10Cert2633_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2633 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2633_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2633.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2633 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2633 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2633 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2633 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2633 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2633 lpqOrder10Cert2633_semantic_valid) s

theorem lpqOrder10Cert2633_real_primal_bound (x : Fin lpqOrder10Cert2633.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2633 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2633 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2633 lpqOrder10Cert2633_valid x h

def lpqOrder10Cert2634 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7315,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 4, 3, 3, 1, 5, 3, 2, 2, 4, 0, 2, 5, 3, 3, 1, 1, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 4, 3, 3, 5, 5, 0, 2, 2, 6, 4, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 1, 3, 5, 1, 1, 6, 4, 4, 0, 2, 5, 1, 3, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 5, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 5, 6, 1, 8, 8, 9, 0, 1, 2, 0, 6, 8, 6, 2, 7, 9, 0, 0, 2, 2, 5, 8, 6, 7, 3, 9, 0, 0, 3, 3, 5, 5, 6, 8, 8, 4, 9, 9, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 0, 6, 2, 0, 6, 8, 6, 7, 7, 9, 0, 0, 7, 2, 5, 8, 6, 8, 8, 9, 0, 0, 2, 8, 5, 5, 6, 8, 8, 9, 9, 9, 2, 0, 9],
  demands := [(1, 2), (1, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2634_valid : lpqSparseCertificateCheck lpqOrder10Cert2634 = true := by
  decide +kernel

theorem lpqOrder10Cert2634_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2634 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2634_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2634.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2634 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2634 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2634 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2634 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2634 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2634 lpqOrder10Cert2634_semantic_valid) s

theorem lpqOrder10Cert2634_real_primal_bound (x : Fin lpqOrder10Cert2634.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2634 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2634 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2634 lpqOrder10Cert2634_valid x h

def lpqOrder10Cert2635 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7316,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 1, 4, 1, 2, 1, 3, 0, 5, 5, 2, 2, 1, 4, 1, 4, 2, 5, 0, 2, 5, 3, 6, 1, 4, 1, 2, 5, 2, 0, 5, 3, 6, 1, 4, 1, 3, 2, 5, 5, 0, 2, 3, 4, 1, 4, 1, 2, 3, 3, 2, 0, 3, 2, 1, 2, 4, 1, 6, 6, 3, 3, 0, 5, 2, 5, 1, 4, 1, 1, 4, 2, 5, 0, 3, 2, 2, 1, 4, 4, 1, 1, 2, 3, 0, 3, 1, 4, 1, 1, 4, 2, 5, 2, 3, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 5, 0, 5, 1, 7, 7, 8, 8, 1, 0, 1, 0, 7, 8, 2, 7, 8, 0, 1, 2, 5, 2, 7, 8, 7, 3, 8, 0, 1, 3, 5, 3, 5, 8, 7, 7, 4, 8, 1, 0, 4, 0, 5, 8, 7, 7, 8, 5, 1, 0, 5, 0, 5, 6, 7, 7, 8, 8, 6, 0, 1, 0, 7, 8, 7, 7, 8, 0, 1, 7, 5, 0, 5, 8, 7, 7, 8, 8, 1, 0, 8, 0, 9, 8, 9, 9, 8, 0, 1, 0, 5, 9],
  demands := [(0, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(169, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2635_valid : lpqSparseCertificateCheck lpqOrder10Cert2635 = true := by
  decide +kernel

theorem lpqOrder10Cert2635_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2635 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2635_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2635.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2635 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2635 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2635 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2635 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2635 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2635 lpqOrder10Cert2635_semantic_valid) s

theorem lpqOrder10Cert2635_real_primal_bound (x : Fin lpqOrder10Cert2635.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2635 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2635 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2635 lpqOrder10Cert2635_valid x h

def lpqOrder10Cert2636 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7317,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 5, 5, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 3, 1, 1, 3, 5, 4, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 8, 9, 0, 1, 1, 1, 0, 8, 6, 2, 8, 9, 0, 2, 2, 2, 0, 8, 8, 8, 3, 9, 0, 1, 1, 3, 3, 9, 8, 8, 9, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 8, 9, 0, 6, 1, 1, 0, 8, 7, 7, 8, 9, 0, 1, 7, 1, 0, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 8, 8, 9, 9, 0, 1, 1, 0, 9],
  demands := [(1, 4), (2, 4), (5, 6), (5, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2636_valid : lpqSparseCertificateCheck lpqOrder10Cert2636 = true := by
  decide +kernel

theorem lpqOrder10Cert2636_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2636 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2636_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2636.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2636 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2636 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2636 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2636 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2636 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2636 lpqOrder10Cert2636_semantic_valid) s

theorem lpqOrder10Cert2636_real_primal_bound (x : Fin lpqOrder10Cert2636.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2636 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2636 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2636 lpqOrder10Cert2636_valid x h

def lpqOrder10Cert2637 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7318,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 4, 4, 5, 1, 1, 5, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 4, 2, 3, 1, 1, 3, 3, 4, 2, 0, 4, 2, 1, 3, 5, 1, 1, 2, 4, 4, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 6, 8, 8, 0, 1, 1, 0, 0, 9, 1, 6, 9, 9, 0, 1, 1, 0, 1, 9, 6, 2, 9, 9, 0, 2, 2, 0, 1, 8, 9, 6, 3, 8, 0, 1, 1, 3, 3, 8, 9, 6, 8, 4, 0, 1, 1, 4, 4, 5, 9, 6, 8, 8, 5, 1, 1, 0, 0, 9, 6, 6, 9, 9, 0, 6, 1, 0, 1, 9, 7, 7, 9, 9, 0, 1, 7, 0, 1, 8, 9, 6, 8, 8, 0, 1, 1, 8, 0, 9, 9, 6, 9, 9, 0, 1, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2637_valid : lpqSparseCertificateCheck lpqOrder10Cert2637 = true := by
  decide +kernel

theorem lpqOrder10Cert2637_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2637 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2637_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2637.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2637 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2637 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2637 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2637 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2637 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2637 lpqOrder10Cert2637_semantic_valid) s

theorem lpqOrder10Cert2637_real_primal_bound (x : Fin lpqOrder10Cert2637.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2637 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2637 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2637 lpqOrder10Cert2637_valid x h

def lpqOrder10Cert2638 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7319,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 5, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 5, 3, 3, 0, 6, 6, 2, 4, 5, 1, 1, 3, 3, 6, 0, 2, 4, 2, 5, 1, 1, 3, 3, 6, 2, 0, 4, 2, 1, 3, 3, 1, 1, 2, 4, 4, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 9, 9, 0, 1, 1, 3, 1, 8, 6, 2, 9, 9, 0, 2, 2, 3, 2, 8, 9, 9, 3, 8, 0, 1, 1, 3, 3, 8, 9, 9, 8, 4, 0, 1, 1, 4, 4, 5, 9, 9, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 9, 9, 0, 6, 1, 3, 1, 8, 7, 7, 9, 9, 0, 1, 7, 3, 1, 8, 9, 9, 8, 8, 0, 1, 1, 8, 3, 8, 9, 9, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9), (6, 8), (7, 8)],
  weights := [25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (355, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2638_valid : lpqSparseCertificateCheck lpqOrder10Cert2638 = true := by
  decide +kernel

theorem lpqOrder10Cert2638_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2638 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2638_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2638.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2638 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2638 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2638 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2638 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2638 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2638 lpqOrder10Cert2638_semantic_valid) s

theorem lpqOrder10Cert2638_real_primal_bound (x : Fin lpqOrder10Cert2638.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2638 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2638 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2638 lpqOrder10Cert2638_valid x h

def lpqOrder10Cert2639 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7320,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 4, 2, 3, 1, 1, 3, 3, 4, 2, 0, 4, 2, 1, 3, 3, 1, 1, 2, 4, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 0, 1, 1, 0, 0, 9, 1, 6, 9, 9, 0, 1, 1, 0, 1, 9, 6, 2, 9, 9, 0, 2, 2, 0, 2, 8, 9, 9, 3, 8, 0, 1, 1, 3, 3, 8, 9, 9, 8, 4, 0, 1, 1, 4, 4, 5, 9, 9, 8, 8, 5, 1, 1, 0, 0, 9, 6, 6, 9, 9, 0, 6, 1, 0, 1, 9, 7, 7, 9, 9, 0, 1, 7, 0, 1, 8, 9, 9, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2639_valid : lpqSparseCertificateCheck lpqOrder10Cert2639 = true := by
  decide +kernel

theorem lpqOrder10Cert2639_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2639 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2639_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2639.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2639 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2639 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2639 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2639 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2639 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2639 lpqOrder10Cert2639_semantic_valid) s

theorem lpqOrder10Cert2639_real_primal_bound (x : Fin lpqOrder10Cert2639.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2639 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2639 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2639 lpqOrder10Cert2639_valid x h

end Erdos23
