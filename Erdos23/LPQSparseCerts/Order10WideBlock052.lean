module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2496 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6516,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 0, 0, 0, 0, 0, 6, 1, 7, 8, 9, 0, 1, 1, 1, 1, 7, 7, 2, 8, 9, 0, 0, 2, 2, 2, 8, 8, 8, 3, 9, 0, 0, 0, 3, 3, 9, 9, 9, 9, 4, 0, 0, 0, 0, 4, 5, 6, 7, 8, 9, 5, 0, 0, 0, 0, 6, 6, 7, 8, 9, 0, 6, 0, 0, 0, 7, 7, 7, 8, 9, 0, 0, 7, 0, 0, 8, 8, 8, 8, 9, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2496_valid : lpqSparseCertificateCheck lpqOrder10Cert2496 = true := by
  decide +kernel

theorem lpqOrder10Cert2496_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2496 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2496_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2496.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2496 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2496 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2496 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2496 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2496 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2496 lpqOrder10Cert2496_semantic_valid) s

theorem lpqOrder10Cert2496_real_primal_bound (x : Fin lpqOrder10Cert2496.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2496 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2496 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2496 lpqOrder10Cert2496_valid x h

def lpqOrder10Cert2497 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6519,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 9, 0, 0, 2, 0, 0, 6, 1, 8, 9, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 0, 2, 2, 3, 9, 9, 7, 3, 7, 0, 0, 3, 2, 3, 9, 9, 7, 7, 4, 0, 0, 4, 2, 4, 5, 6, 8, 9, 9, 5, 0, 2, 0, 0, 6, 6, 8, 9, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 3, 8, 8, 8, 9, 9, 0, 0, 2, 8, 0, 9, 9, 8, 9, 9, 0, 0, 3, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2497_valid : lpqSparseCertificateCheck lpqOrder10Cert2497 = true := by
  decide +kernel

theorem lpqOrder10Cert2497_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2497 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2497_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2497.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2497 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2497 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2497 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2497 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2497 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2497 lpqOrder10Cert2497_semantic_valid) s

theorem lpqOrder10Cert2497_real_primal_bound (x : Fin lpqOrder10Cert2497.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2497 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2497 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2497 lpqOrder10Cert2497_valid x h

def lpqOrder10Cert2498 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6520,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 1, 1, 3, 2, 3, 2, 0, 2, 2, 3, 3, 1, 1, 2, 1, 4, 2, 0, 2, 3, 3, 3, 1, 2, 1, 4, 2, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 4, 1, 3, 3, 3, 2, 0, 2, 2, 1, 4, 1, 1, 3, 3, 2, 2, 0, 2, 1, 2, 3, 1, 1, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 3, 3, 1, 1, 1, 4, 4, 2, 2, 3, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 8, 5, 1, 6, 1, 7, 7, 8, 0, 1, 1, 6, 1, 6, 7, 2, 7, 8, 8, 1, 2, 7, 2, 6, 7, 7, 3, 8, 8, 1, 3, 7, 3, 5, 6, 7, 7, 4, 8, 8, 8, 4, 1, 5, 6, 7, 7, 8, 5, 0, 8, 5, 1, 6, 6, 7, 7, 8, 0, 6, 1, 6, 1, 6, 7, 7, 7, 8, 8, 1, 7, 7, 1, 5, 6, 7, 7, 8, 8, 8, 8, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 6, 9],
  demands := [(0, 2), (0, 3), (4, 9), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(327, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2498_valid : lpqSparseCertificateCheck lpqOrder10Cert2498 = true := by
  decide +kernel

theorem lpqOrder10Cert2498_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2498 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2498_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2498.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2498 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2498 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2498 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2498 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2498 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2498 lpqOrder10Cert2498_semantic_valid) s

theorem lpqOrder10Cert2498_real_primal_bound (x : Fin lpqOrder10Cert2498.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2498 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2498 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2498 lpqOrder10Cert2498_valid x h

def lpqOrder10Cert2499 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6521,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 1, 2, 6, 1, 7, 8, 8, 0, 1, 1, 1, 2, 7, 7, 2, 8, 8, 0, 0, 2, 2, 2, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 1, 2, 6, 6, 7, 8, 8, 0, 6, 0, 1, 2, 7, 7, 7, 8, 8, 0, 0, 7, 1, 2, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 7, 7, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(398, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2499_valid : lpqSparseCertificateCheck lpqOrder10Cert2499 = true := by
  decide +kernel

theorem lpqOrder10Cert2499_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2499 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2499_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2499.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2499 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2499 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2499 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2499 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2499 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2499 lpqOrder10Cert2499_semantic_valid) s

theorem lpqOrder10Cert2499_real_primal_bound (x : Fin lpqOrder10Cert2499.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2499 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2499 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2499 lpqOrder10Cert2499_valid x h

def lpqOrder10Cert2500 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6522,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 0, 2, 6, 1, 7, 8, 8, 0, 1, 1, 1, 2, 7, 7, 2, 8, 8, 0, 0, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 0, 2, 6, 6, 7, 8, 8, 0, 6, 0, 0, 2, 7, 7, 7, 8, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 7, 7, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2500_valid : lpqSparseCertificateCheck lpqOrder10Cert2500 = true := by
  decide +kernel

theorem lpqOrder10Cert2500_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2500 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2500_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2500.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2500 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2500 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2500 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2500 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2500 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2500 lpqOrder10Cert2500_semantic_valid) s

theorem lpqOrder10Cert2500_real_primal_bound (x : Fin lpqOrder10Cert2500.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2500 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2500 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2500 lpqOrder10Cert2500_valid x h

def lpqOrder10Cert2501 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6533,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 0, 7, 7, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 6, 7, 9, 4, 9, 0, 0, 0, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2501_valid : lpqSparseCertificateCheck lpqOrder10Cert2501 = true := by
  decide +kernel

theorem lpqOrder10Cert2501_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2501 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2501_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2501.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2501 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2501 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2501 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2501 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2501 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2501 lpqOrder10Cert2501_semantic_valid) s

theorem lpqOrder10Cert2501_real_primal_bound (x : Fin lpqOrder10Cert2501.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2501 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2501 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2501 lpqOrder10Cert2501_valid x h

def lpqOrder10Cert2502 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6534,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 0, 0, 0, 0, 1, 6, 1, 7, 8, 9, 0, 1, 1, 1, 1, 7, 7, 2, 8, 9, 0, 0, 2, 2, 2, 8, 8, 8, 3, 9, 0, 0, 0, 3, 3, 6, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 6, 7, 8, 9, 5, 0, 0, 0, 1, 6, 6, 7, 8, 9, 0, 6, 0, 0, 1, 7, 7, 7, 8, 9, 0, 0, 7, 0, 1, 8, 8, 8, 8, 9, 0, 0, 0, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2502_valid : lpqSparseCertificateCheck lpqOrder10Cert2502 = true := by
  decide +kernel

theorem lpqOrder10Cert2502_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2502 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2502_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2502.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2502 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2502 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2502 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2502 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2502 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2502 lpqOrder10Cert2502_semantic_valid) s

theorem lpqOrder10Cert2502_real_primal_bound (x : Fin lpqOrder10Cert2502.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2502 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2502 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2502 lpqOrder10Cert2502_valid x h

def lpqOrder10Cert2503 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6535,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 0, 0, 0, 1, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 0, 2, 2, 2, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 9, 9, 5, 0, 0, 1, 0, 6, 6, 7, 9, 9, 0, 6, 0, 1, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2503_valid : lpqSparseCertificateCheck lpqOrder10Cert2503 = true := by
  decide +kernel

theorem lpqOrder10Cert2503_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2503 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2503_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2503.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2503 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2503 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2503 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2503 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2503 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2503 lpqOrder10Cert2503_semantic_valid) s

theorem lpqOrder10Cert2503_real_primal_bound (x : Fin lpqOrder10Cert2503.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2503 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2503 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2503 lpqOrder10Cert2503_valid x h

def lpqOrder10Cert2504 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6592,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 9, 0, 0, 2, 0, 0, 6, 1, 8, 9, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 9, 8, 7, 3, 9, 0, 0, 3, 2, 3, 9, 6, 9, 9, 4, 0, 0, 2, 0, 4, 5, 6, 8, 9, 9, 5, 0, 2, 0, 0, 6, 6, 8, 9, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 9, 9, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2504_valid : lpqSparseCertificateCheck lpqOrder10Cert2504 = true := by
  decide +kernel

theorem lpqOrder10Cert2504_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2504 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2504_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2504.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2504 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2504 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2504 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2504 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2504 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2504 lpqOrder10Cert2504_semantic_valid) s

theorem lpqOrder10Cert2504_real_primal_bound (x : Fin lpqOrder10Cert2504.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2504 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2504 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2504 lpqOrder10Cert2504_valid x h

def lpqOrder10Cert2505 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6593,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 5, 6, 1, 7, 8, 9, 0, 1, 1, 1, 6, 8, 7, 2, 8, 9, 0, 1, 2, 2, 6, 8, 8, 8, 3, 9, 0, 0, 1, 3, 5, 5, 6, 8, 8, 4, 9, 9, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 5, 6, 6, 8, 8, 9, 0, 6, 1, 0, 6, 6, 7, 7, 8, 9, 0, 1, 7, 1, 6, 8, 8, 8, 8, 9, 0, 0, 1, 8, 5, 5, 6, 8, 8, 9, 9, 9, 1, 0, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2505_valid : lpqSparseCertificateCheck lpqOrder10Cert2505 = true := by
  decide +kernel

theorem lpqOrder10Cert2505_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2505 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2505_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2505.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2505 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2505 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2505 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2505 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2505 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2505 lpqOrder10Cert2505_semantic_valid) s

theorem lpqOrder10Cert2505_real_primal_bound (x : Fin lpqOrder10Cert2505.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2505 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2505 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2505 lpqOrder10Cert2505_valid x h

def lpqOrder10Cert2506 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6594,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 5, 6, 1, 7, 8, 9, 0, 1, 1, 1, 6, 8, 7, 2, 8, 9, 0, 1, 2, 2, 8, 8, 8, 8, 3, 9, 0, 0, 1, 3, 8, 5, 6, 8, 8, 4, 9, 9, 1, 9, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 5, 6, 6, 8, 8, 9, 0, 6, 1, 0, 6, 6, 7, 7, 8, 9, 0, 1, 7, 1, 6, 8, 8, 8, 8, 9, 0, 0, 1, 8, 8, 5, 6, 8, 8, 9, 9, 9, 1, 9, 9],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2506_valid : lpqSparseCertificateCheck lpqOrder10Cert2506 = true := by
  decide +kernel

theorem lpqOrder10Cert2506_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2506 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2506_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2506.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2506 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2506 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2506 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2506 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2506 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2506 lpqOrder10Cert2506_semantic_valid) s

theorem lpqOrder10Cert2506_real_primal_bound (x : Fin lpqOrder10Cert2506.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2506 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2506 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2506 lpqOrder10Cert2506_valid x h

def lpqOrder10Cert2507 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6607,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 4, 3, 3, 1, 3, 1, 4, 2, 2, 4, 0, 5, 3, 3, 1, 3, 1, 3, 3, 3, 5, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 8, 0, 1, 0, 2, 0, 9, 1, 8, 9, 8, 0, 1, 2, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 0, 7, 9, 7, 3, 8, 0, 1, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 1, 5, 9, 7, 7, 8, 5, 1, 0, 2, 0, 9, 6, 8, 9, 8, 0, 6, 2, 1, 1, 7, 9, 7, 7, 8, 0, 1, 7, 2, 0, 9, 8, 8, 9, 8, 0, 1, 2, 8, 1, 9, 9, 7, 9, 8, 0, 1, 0, 1, 9],
  demands := [(0, 4), (3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2507_valid : lpqSparseCertificateCheck lpqOrder10Cert2507 = true := by
  decide +kernel

theorem lpqOrder10Cert2507_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2507 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2507_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2507.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2507 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2507 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2507 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2507 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2507 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2507 lpqOrder10Cert2507_semantic_valid) s

theorem lpqOrder10Cert2507_real_primal_bound (x : Fin lpqOrder10Cert2507.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2507 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2507 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2507 lpqOrder10Cert2507_valid x h

def lpqOrder10Cert2508 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6609,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 9, 8, 0, 1, 1, 0, 1, 8, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 9, 8, 3, 8, 0, 0, 2, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 2, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 9, 8, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 6, 9, 9, 9, 8, 0, 1, 1, 2, 9],
  demands := [(1, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2508_valid : lpqSparseCertificateCheck lpqOrder10Cert2508 = true := by
  decide +kernel

theorem lpqOrder10Cert2508_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2508 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2508_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2508.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2508 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2508 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2508 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2508 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2508 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2508 lpqOrder10Cert2508_semantic_valid) s

theorem lpqOrder10Cert2508_real_primal_bound (x : Fin lpqOrder10Cert2508.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2508 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2508 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2508 lpqOrder10Cert2508_valid x h

def lpqOrder10Cert2509 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6612,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 8, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 1, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 1, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2509_valid : lpqSparseCertificateCheck lpqOrder10Cert2509 = true := by
  decide +kernel

theorem lpqOrder10Cert2509_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2509 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2509_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2509.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2509 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2509 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2509 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2509 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2509 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2509 lpqOrder10Cert2509_semantic_valid) s

theorem lpqOrder10Cert2509_real_primal_bound (x : Fin lpqOrder10Cert2509.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2509 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2509 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2509 lpqOrder10Cert2509_valid x h

def lpqOrder10Cert2510 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6614,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 9, 8, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 0, 2, 2, 2, 8, 9, 7, 3, 9, 0, 0, 3, 3, 2, 9, 9, 9, 8, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 9, 7, 7, 9, 0, 0, 7, 2, 2, 8, 6, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(1, 3), (3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2510_valid : lpqSparseCertificateCheck lpqOrder10Cert2510 = true := by
  decide +kernel

theorem lpqOrder10Cert2510_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2510 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2510_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2510.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2510 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2510 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2510 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2510 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2510 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2510 lpqOrder10Cert2510_semantic_valid) s

theorem lpqOrder10Cert2510_real_primal_bound (x : Fin lpqOrder10Cert2510.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2510 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2510 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2510 lpqOrder10Cert2510_valid x h

def lpqOrder10Cert2511 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6615,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 1, 6, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 0, 2, 2, 2, 8, 9, 7, 3, 9, 0, 0, 3, 3, 3, 6, 9, 9, 9, 4, 0, 1, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 1, 6, 6, 8, 8, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 9, 0, 0, 7, 2, 2, 8, 6, 8, 8, 9, 0, 0, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2511_valid : lpqSparseCertificateCheck lpqOrder10Cert2511 = true := by
  decide +kernel

theorem lpqOrder10Cert2511_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2511 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2511_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2511.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2511 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2511 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2511 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2511 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2511 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2511 lpqOrder10Cert2511_semantic_valid) s

theorem lpqOrder10Cert2511_real_primal_bound (x : Fin lpqOrder10Cert2511.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2511 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2511 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2511 lpqOrder10Cert2511_valid x h

def lpqOrder10Cert2512 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6616,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 0, 2, 2, 2, 8, 9, 7, 3, 9, 0, 0, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 9, 7, 7, 9, 0, 0, 7, 2, 2, 8, 6, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2512_valid : lpqSparseCertificateCheck lpqOrder10Cert2512 = true := by
  decide +kernel

theorem lpqOrder10Cert2512_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2512 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2512_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2512.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2512 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2512 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2512 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2512 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2512 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2512 lpqOrder10Cert2512_semantic_valid) s

theorem lpqOrder10Cert2512_real_primal_bound (x : Fin lpqOrder10Cert2512.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2512 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2512 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2512 lpqOrder10Cert2512_valid x h

def lpqOrder10Cert2513 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6630,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 4, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 7, 9, 0, 1, 0, 2, 0, 9, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 7, 9, 0, 1, 2, 2, 0, 7, 8, 7, 3, 9, 0, 1, 3, 3, 0, 9, 9, 7, 7, 4, 0, 1, 0, 1, 4, 5, 9, 7, 7, 9, 5, 1, 0, 2, 0, 9, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 9, 7, 7, 9, 0, 1, 7, 2, 0, 9, 8, 8, 8, 9, 0, 1, 2, 8, 1, 9, 9, 7, 7, 9, 0, 1, 0, 1, 9],
  demands := [(2, 4), (3, 4), (5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (198, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2513_valid : lpqSparseCertificateCheck lpqOrder10Cert2513 = true := by
  decide +kernel

theorem lpqOrder10Cert2513_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2513 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2513_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2513.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2513 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2513 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2513 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2513 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2513 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2513 lpqOrder10Cert2513_semantic_valid) s

theorem lpqOrder10Cert2513_real_primal_bound (x : Fin lpqOrder10Cert2513.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2513 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2513 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2513 lpqOrder10Cert2513_valid x h

def lpqOrder10Cert2514 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6632,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 4, 3, 3, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 9, 0, 5, 6, 1, 8, 8, 9, 0, 1, 9, 0, 6, 8, 6, 2, 7, 9, 9, 9, 2, 2, 7, 8, 6, 7, 3, 9, 9, 9, 3, 3, 7, 5, 6, 7, 7, 4, 9, 9, 9, 0, 4, 5, 6, 8, 8, 9, 5, 0, 9, 0, 5, 6, 6, 8, 8, 9, 0, 6, 9, 0, 6, 8, 6, 7, 7, 9, 9, 9, 7, 2, 7, 8, 6, 8, 8, 9, 0, 0, 2, 8, 5, 5, 6, 7, 7, 9, 9, 9, 9, 0, 9],
  demands := [(1, 2), (1, 3), (4, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2514_valid : lpqSparseCertificateCheck lpqOrder10Cert2514 = true := by
  decide +kernel

theorem lpqOrder10Cert2514_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2514 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2514_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2514.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2514 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2514 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2514 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2514 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2514 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2514 lpqOrder10Cert2514_semantic_valid) s

theorem lpqOrder10Cert2514_real_primal_bound (x : Fin lpqOrder10Cert2514.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2514 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2514 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2514 lpqOrder10Cert2514_valid x h

def lpqOrder10Cert2515 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6634,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 4, 3, 3, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 9, 0, 5, 6, 1, 8, 8, 9, 0, 1, 9, 0, 6, 8, 6, 2, 7, 9, 9, 9, 2, 2, 7, 8, 6, 7, 3, 9, 9, 9, 3, 3, 7, 5, 6, 7, 7, 4, 9, 9, 9, 9, 4, 5, 6, 8, 8, 9, 5, 0, 9, 0, 5, 6, 6, 8, 8, 9, 0, 6, 9, 0, 6, 8, 6, 7, 7, 9, 9, 9, 7, 2, 7, 8, 6, 8, 8, 9, 0, 0, 2, 8, 8, 5, 6, 7, 7, 9, 9, 9, 9, 9, 9],
  demands := [(1, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2515_valid : lpqSparseCertificateCheck lpqOrder10Cert2515 = true := by
  decide +kernel

theorem lpqOrder10Cert2515_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2515 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2515_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2515.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2515 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2515 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2515 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2515 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2515 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2515 lpqOrder10Cert2515_semantic_valid) s

theorem lpqOrder10Cert2515_real_primal_bound (x : Fin lpqOrder10Cert2515.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2515 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2515 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2515 lpqOrder10Cert2515_valid x h

def lpqOrder10Cert2516 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6639,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 8, 9, 0, 0, 2, 1, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 9, 8, 2, 7, 9, 0, 1, 2, 2, 2, 9, 8, 7, 3, 9, 0, 1, 3, 3, 2, 9, 9, 9, 8, 4, 0, 0, 2, 1, 4, 5, 6, 9, 8, 9, 5, 0, 2, 1, 0, 6, 6, 9, 8, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 9, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 1, 9, 9, 9, 8, 9, 0, 0, 2, 1, 9],
  demands := [(0, 3), (3, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2516_valid : lpqSparseCertificateCheck lpqOrder10Cert2516 = true := by
  decide +kernel

theorem lpqOrder10Cert2516_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2516 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2516_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2516.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2516 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2516 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2516 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2516 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2516 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2516 lpqOrder10Cert2516_semantic_valid) s

theorem lpqOrder10Cert2516_real_primal_bound (x : Fin lpqOrder10Cert2516.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2516 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2516 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2516 lpqOrder10Cert2516_valid x h

def lpqOrder10Cert2517 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6640,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 1, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 0, 9, 8, 2, 7, 9, 0, 1, 2, 2, 2, 9, 8, 7, 3, 9, 0, 1, 3, 3, 3, 9, 6, 9, 9, 4, 0, 0, 2, 2, 4, 5, 6, 9, 9, 9, 5, 0, 2, 1, 0, 6, 6, 9, 9, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 9, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 2, 9, 6, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(1, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2517_valid : lpqSparseCertificateCheck lpqOrder10Cert2517 = true := by
  decide +kernel

theorem lpqOrder10Cert2517_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2517 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2517_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2517.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2517 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2517 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2517 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2517 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2517 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2517 lpqOrder10Cert2517_semantic_valid) s

theorem lpqOrder10Cert2517_real_primal_bound (x : Fin lpqOrder10Cert2517.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2517 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2517 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2517 lpqOrder10Cert2517_valid x h

def lpqOrder10Cert2518 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6641,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 5, 5, 5, 0, 2, 6, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 1, 1, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 6, 8, 2, 7, 9, 0, 1, 2, 2, 2, 6, 8, 7, 3, 9, 0, 1, 3, 3, 3, 6, 9, 9, 9, 4, 0, 1, 2, 1, 4, 5, 6, 8, 8, 9, 5, 0, 2, 1, 1, 6, 6, 8, 8, 9, 0, 6, 2, 1, 1, 6, 8, 7, 7, 9, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 1, 6, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2518_valid : lpqSparseCertificateCheck lpqOrder10Cert2518 = true := by
  decide +kernel

theorem lpqOrder10Cert2518_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2518 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2518_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2518.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2518 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2518 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2518 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2518 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2518 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2518 lpqOrder10Cert2518_semantic_valid) s

theorem lpqOrder10Cert2518_real_primal_bound (x : Fin lpqOrder10Cert2518.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2518 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2518 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2518 lpqOrder10Cert2518_valid x h

def lpqOrder10Cert2519 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6642,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 1, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 9, 8, 2, 7, 9, 0, 1, 2, 2, 2, 9, 8, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 2, 1, 4, 5, 6, 9, 9, 9, 5, 0, 2, 1, 0, 6, 6, 9, 9, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 9, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 2, 1, 9],
  demands := [(5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2519_valid : lpqSparseCertificateCheck lpqOrder10Cert2519 = true := by
  decide +kernel

theorem lpqOrder10Cert2519_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2519 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2519_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2519.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2519 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2519 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2519 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2519 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2519 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2519 lpqOrder10Cert2519_semantic_valid) s

theorem lpqOrder10Cert2519_real_primal_bound (x : Fin lpqOrder10Cert2519.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2519 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2519 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2519 lpqOrder10Cert2519_valid x h

def lpqOrder10Cert2520 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6658,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 6, 7, 9, 9, 0, 0, 1, 3, 0, 6, 1, 7, 9, 9, 0, 1, 1, 2, 0, 6, 7, 2, 8, 8, 0, 1, 2, 2, 3, 9, 7, 8, 3, 8, 0, 0, 2, 3, 3, 9, 7, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 7, 9, 9, 5, 0, 1, 3, 0, 6, 6, 7, 9, 9, 0, 6, 1, 3, 0, 6, 7, 7, 8, 8, 0, 1, 7, 2, 0, 9, 7, 8, 8, 8, 0, 1, 2, 8, 3, 9, 6, 8, 9, 9, 0, 0, 1, 3, 9],
  demands := [(0, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 8), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (99, ((25 : ℚ) / (2 : ℚ))), (398, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2520_valid : lpqSparseCertificateCheck lpqOrder10Cert2520 = true := by
  decide +kernel

theorem lpqOrder10Cert2520_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2520 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2520_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2520.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2520 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2520 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2520 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2520 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2520 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2520 lpqOrder10Cert2520_semantic_valid) s

theorem lpqOrder10Cert2520_real_primal_bound (x : Fin lpqOrder10Cert2520.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2520 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2520 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2520 lpqOrder10Cert2520_valid x h

def lpqOrder10Cert2521 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6660,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 2, 4, 2, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 5, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 0, 1, 2, 0, 0, 8, 1, 8, 9, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 1, 2, 2, 3, 9, 8, 7, 3, 7, 0, 1, 3, 2, 3, 9, 8, 7, 7, 4, 0, 1, 4, 2, 4, 5, 8, 8, 9, 9, 5, 1, 2, 0, 0, 8, 6, 8, 9, 9, 0, 6, 2, 1, 0, 8, 8, 7, 7, 7, 0, 1, 7, 2, 3, 8, 8, 8, 9, 9, 0, 1, 2, 8, 0, 9, 8, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(1, 3), (1, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2521_valid : lpqSparseCertificateCheck lpqOrder10Cert2521 = true := by
  decide +kernel

theorem lpqOrder10Cert2521_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2521 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2521_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2521.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2521 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2521 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2521 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2521 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2521 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2521 lpqOrder10Cert2521_semantic_valid) s

theorem lpqOrder10Cert2521_real_primal_bound (x : Fin lpqOrder10Cert2521.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2521 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2521 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2521 lpqOrder10Cert2521_valid x h

def lpqOrder10Cert2522 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6662,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 7, 9, 0, 0, 9, 1, 5, 6, 1, 8, 8, 9, 0, 1, 9, 1, 6, 5, 8, 2, 7, 9, 9, 9, 2, 2, 7, 5, 8, 7, 3, 9, 9, 9, 3, 3, 7, 5, 6, 7, 7, 4, 9, 9, 9, 1, 4, 5, 6, 7, 7, 9, 5, 0, 9, 1, 5, 6, 6, 8, 8, 9, 0, 6, 9, 1, 6, 5, 8, 7, 7, 9, 9, 9, 7, 2, 7, 6, 8, 8, 8, 9, 0, 1, 2, 8, 6, 5, 6, 7, 7, 9, 9, 9, 9, 1, 9],
  demands := [(0, 2), (0, 3), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2522_valid : lpqSparseCertificateCheck lpqOrder10Cert2522 = true := by
  decide +kernel

theorem lpqOrder10Cert2522_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2522 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2522_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2522.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2522 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2522 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2522 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2522 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2522 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2522 lpqOrder10Cert2522_semantic_valid) s

theorem lpqOrder10Cert2522_real_primal_bound (x : Fin lpqOrder10Cert2522.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2522 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2522 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2522 lpqOrder10Cert2522_valid x h

def lpqOrder10Cert2523 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6663,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 7, 9, 0, 0, 9, 9, 5, 6, 1, 8, 8, 9, 0, 1, 9, 1, 6, 5, 8, 2, 7, 9, 9, 9, 2, 2, 7, 5, 8, 7, 3, 9, 9, 9, 3, 3, 7, 5, 6, 7, 7, 4, 9, 9, 9, 9, 4, 5, 6, 7, 7, 9, 5, 0, 9, 9, 5, 6, 6, 8, 8, 9, 0, 6, 9, 1, 6, 5, 8, 7, 7, 9, 9, 9, 7, 2, 7, 6, 8, 8, 8, 9, 9, 1, 2, 8, 8, 5, 6, 7, 7, 9, 9, 9, 9, 9, 9],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2523_valid : lpqSparseCertificateCheck lpqOrder10Cert2523 = true := by
  decide +kernel

theorem lpqOrder10Cert2523_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2523 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2523_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2523.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2523 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2523 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2523 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2523 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2523 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2523 lpqOrder10Cert2523_semantic_valid) s

theorem lpqOrder10Cert2523_real_primal_bound (x : Fin lpqOrder10Cert2523.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2523 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2523 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2523 lpqOrder10Cert2523_valid x h

def lpqOrder10Cert2524 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6664,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2524_valid : lpqSparseCertificateCheck lpqOrder10Cert2524 = true := by
  decide +kernel

theorem lpqOrder10Cert2524_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2524 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2524_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2524.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2524 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2524 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2524 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2524 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2524 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2524 lpqOrder10Cert2524_semantic_valid) s

theorem lpqOrder10Cert2524_real_primal_bound (x : Fin lpqOrder10Cert2524.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2524 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2524 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2524 lpqOrder10Cert2524_valid x h

def lpqOrder10Cert2525 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6669,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 4, 3, 3, 1, 5, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 1, 3, 5, 1, 1, 4, 4, 4, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 5, 6, 1, 8, 8, 9, 0, 1, 2, 0, 6, 8, 6, 2, 7, 9, 0, 0, 2, 2, 8, 8, 6, 7, 3, 9, 0, 0, 3, 3, 8, 5, 6, 8, 8, 4, 9, 9, 2, 9, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 0, 6, 2, 0, 6, 8, 6, 7, 7, 9, 0, 0, 7, 2, 8, 8, 6, 8, 8, 9, 0, 0, 2, 8, 8, 5, 6, 8, 8, 9, 9, 9, 2, 9, 9],
  demands := [(1, 2), (1, 3), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2525_valid : lpqSparseCertificateCheck lpqOrder10Cert2525 = true := by
  decide +kernel

theorem lpqOrder10Cert2525_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2525 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2525_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2525.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2525 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2525 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2525 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2525 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2525 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2525 lpqOrder10Cert2525_semantic_valid) s

theorem lpqOrder10Cert2525_real_primal_bound (x : Fin lpqOrder10Cert2525.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2525 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2525 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2525 lpqOrder10Cert2525_valid x h

def lpqOrder10Cert2526 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6670,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 3, 1, 3, 5, 5, 5, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 1, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 6, 7, 2, 8, 8, 0, 1, 2, 2, 2, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 1, 5, 6, 7, 8, 8, 5, 0, 1, 1, 1, 6, 6, 7, 8, 8, 0, 6, 1, 1, 1, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2526_valid : lpqSparseCertificateCheck lpqOrder10Cert2526 = true := by
  decide +kernel

theorem lpqOrder10Cert2526_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2526 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2526_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2526.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2526 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2526 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2526 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2526 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2526 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2526 lpqOrder10Cert2526_semantic_valid) s

theorem lpqOrder10Cert2526_real_primal_bound (x : Fin lpqOrder10Cert2526.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2526 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2526 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2526 lpqOrder10Cert2526_valid x h

def lpqOrder10Cert2527 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6671,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 1, 1, 5, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 1, 5, 3, 1, 1, 4, 4, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 9, 5, 6, 1, 8, 8, 9, 0, 1, 2, 1, 6, 6, 8, 2, 7, 9, 9, 1, 2, 2, 8, 6, 8, 7, 3, 9, 9, 1, 3, 3, 8, 5, 6, 8, 8, 4, 9, 9, 2, 9, 4, 5, 6, 8, 8, 9, 5, 0, 2, 9, 5, 6, 6, 8, 8, 9, 0, 6, 2, 1, 6, 6, 8, 7, 7, 9, 9, 1, 7, 2, 8, 6, 8, 8, 8, 9, 9, 1, 2, 8, 8, 5, 6, 8, 8, 9, 9, 9, 2, 9, 9],
  demands := [(0, 2), (0, 3), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2527_valid : lpqSparseCertificateCheck lpqOrder10Cert2527 = true := by
  decide +kernel

theorem lpqOrder10Cert2527_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2527 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2527_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2527.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2527 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2527 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2527 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2527 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2527 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2527 lpqOrder10Cert2527_semantic_valid) s

theorem lpqOrder10Cert2527_real_primal_bound (x : Fin lpqOrder10Cert2527.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2527 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2527 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2527 lpqOrder10Cert2527_valid x h

def lpqOrder10Cert2528 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6672,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 1, 3, 5, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 6, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 1, 3, 6, 1, 7, 8, 8, 0, 1, 1, 1, 3, 7, 7, 2, 8, 8, 0, 0, 2, 2, 3, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 1, 3, 6, 6, 7, 8, 8, 0, 6, 0, 1, 3, 7, 7, 7, 8, 8, 0, 0, 7, 1, 3, 6, 8, 8, 8, 8, 0, 1, 1, 8, 3, 6, 8, 8, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(396, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2528_valid : lpqSparseCertificateCheck lpqOrder10Cert2528 = true := by
  decide +kernel

theorem lpqOrder10Cert2528_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2528 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2528_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2528.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2528 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2528 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2528 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2528 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2528 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2528 lpqOrder10Cert2528_semantic_valid) s

theorem lpqOrder10Cert2528_real_primal_bound (x : Fin lpqOrder10Cert2528.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2528 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2528 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2528 lpqOrder10Cert2528_valid x h

def lpqOrder10Cert2529 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6673,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 0, 3, 6, 1, 7, 8, 8, 0, 1, 1, 1, 3, 7, 7, 2, 8, 8, 0, 0, 2, 2, 3, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 0, 3, 6, 6, 7, 8, 8, 0, 6, 0, 0, 3, 7, 7, 7, 8, 8, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 3, 8, 8, 8, 9, 9, 0, 0, 0, 3, 9],
  demands := [(5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2529_valid : lpqSparseCertificateCheck lpqOrder10Cert2529 = true := by
  decide +kernel

theorem lpqOrder10Cert2529_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2529 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2529_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2529.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2529 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2529 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2529 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2529 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2529 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2529 lpqOrder10Cert2529_semantic_valid) s

theorem lpqOrder10Cert2529_real_primal_bound (x : Fin lpqOrder10Cert2529.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2529 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2529 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2529 lpqOrder10Cert2529_valid x h

def lpqOrder10Cert2530 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6680,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 3, 1, 3, 3, 3, 5, 0, 4, 4, 2, 2, 3, 1, 3, 5, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 9, 7, 0, 1, 2, 0, 0, 8, 1, 8, 9, 7, 0, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 1, 2, 2, 2, 9, 8, 7, 3, 7, 0, 1, 3, 2, 3, 8, 8, 7, 7, 4, 0, 1, 4, 2, 2, 5, 8, 8, 9, 7, 5, 1, 2, 0, 0, 8, 6, 8, 9, 7, 0, 6, 2, 1, 0, 8, 8, 7, 7, 7, 0, 1, 7, 2, 2, 8, 8, 8, 9, 7, 0, 1, 2, 8, 0, 9, 8, 9, 9, 7, 0, 1, 2, 0, 9],
  demands := [(0, 4), (1, 3), (1, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2530_valid : lpqSparseCertificateCheck lpqOrder10Cert2530 = true := by
  decide +kernel

theorem lpqOrder10Cert2530_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2530 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2530_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2530.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2530 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2530 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2530 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2530 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2530 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2530 lpqOrder10Cert2530_semantic_valid) s

theorem lpqOrder10Cert2530_real_primal_bound (x : Fin lpqOrder10Cert2530.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2530 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2530 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2530 lpqOrder10Cert2530_valid x h

def lpqOrder10Cert2531 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6681,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 2, 6, 1, 7, 8, 9, 0, 1, 1, 0, 2, 8, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 6, 8, 3, 9, 0, 0, 2, 3, 3, 8, 7, 9, 9, 4, 0, 1, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 2, 6, 6, 8, 8, 9, 0, 6, 1, 0, 2, 6, 7, 7, 8, 9, 0, 1, 7, 2, 2, 8, 6, 8, 8, 9, 0, 0, 2, 8, 2, 8, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 3), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2531_valid : lpqSparseCertificateCheck lpqOrder10Cert2531 = true := by
  decide +kernel

theorem lpqOrder10Cert2531_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2531 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2531_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2531.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2531 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2531 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2531 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2531 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2531 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2531 lpqOrder10Cert2531_semantic_valid) s

theorem lpqOrder10Cert2531_real_primal_bound (x : Fin lpqOrder10Cert2531.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2531 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2531 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2531 lpqOrder10Cert2531_valid x h

def lpqOrder10Cert2532 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6682,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 4, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 3, 3, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 1, 6, 1, 9, 8, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 0, 2, 2, 2, 8, 9, 7, 3, 9, 0, 0, 3, 3, 2, 6, 9, 9, 7, 4, 0, 1, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 1, 6, 6, 8, 8, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 9, 0, 0, 7, 2, 2, 8, 6, 8, 8, 9, 0, 0, 2, 8, 2, 6, 9, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 3), (3, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (3 : ℚ))), (68, ((25 : ℚ) / (3 : ℚ))), (297, ((25 : ℚ) / (3 : ℚ))), (462, ((25 : ℚ) / (3 : ℚ)))],
  dualUpper := [],
  recordedValue := ((200 : ℚ) / (3 : ℚ))
}
theorem lpqOrder10Cert2532_valid : lpqSparseCertificateCheck lpqOrder10Cert2532 = true := by
  decide +kernel

theorem lpqOrder10Cert2532_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2532 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2532_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2532.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2532 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2532 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2532 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2532 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2532 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2532 lpqOrder10Cert2532_semantic_valid) s

theorem lpqOrder10Cert2532_real_primal_bound (x : Fin lpqOrder10Cert2532.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2532 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2532 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2532 lpqOrder10Cert2532_valid x h

def lpqOrder10Cert2533 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6683,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 5, 5, 5, 0, 2, 6, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 1, 1, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 6, 8, 2, 7, 9, 0, 1, 2, 2, 2, 6, 8, 7, 3, 9, 0, 1, 3, 3, 2, 6, 9, 9, 8, 4, 0, 1, 2, 1, 4, 5, 6, 8, 8, 9, 5, 0, 2, 1, 1, 6, 6, 8, 8, 9, 0, 6, 2, 1, 1, 6, 8, 7, 7, 9, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 1, 6, 9, 9, 8, 9, 0, 1, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (3, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ))), (4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2533_valid : lpqSparseCertificateCheck lpqOrder10Cert2533 = true := by
  decide +kernel

theorem lpqOrder10Cert2533_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2533 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2533_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2533.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2533 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2533 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2533 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2533 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2533 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2533 lpqOrder10Cert2533_semantic_valid) s

theorem lpqOrder10Cert2533_real_primal_bound (x : Fin lpqOrder10Cert2533.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2533 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2533 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2533 lpqOrder10Cert2533_valid x h

def lpqOrder10Cert2534 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6684,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 1, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 2, 6, 9, 9, 8, 4, 0, 1, 2, 1, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 1, 6, 6, 8, 8, 9, 0, 6, 2, 0, 1, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 1, 6, 9, 9, 8, 9, 0, 1, 2, 1, 9],
  demands := [(0, 4), (3, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2534_valid : lpqSparseCertificateCheck lpqOrder10Cert2534 = true := by
  decide +kernel

theorem lpqOrder10Cert2534_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2534 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2534_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2534.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2534 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2534 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2534 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2534 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2534 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2534 lpqOrder10Cert2534_semantic_valid) s

theorem lpqOrder10Cert2534_real_primal_bound (x : Fin lpqOrder10Cert2534.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2534 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2534 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2534 lpqOrder10Cert2534_valid x h

def lpqOrder10Cert2535 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6685,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 5, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 0, 0, 2, 1, 0, 6, 1, 8, 7, 8, 0, 1, 2, 1, 1, 9, 8, 2, 7, 8, 0, 1, 2, 2, 2, 9, 8, 7, 3, 8, 0, 1, 3, 2, 2, 9, 8, 8, 7, 4, 0, 1, 2, 4, 4, 5, 6, 9, 7, 9, 5, 0, 2, 1, 0, 6, 6, 9, 7, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 7, 8, 0, 1, 2, 8, 1, 9, 9, 9, 7, 9, 0, 0, 2, 1, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2535_valid : lpqSparseCertificateCheck lpqOrder10Cert2535 = true := by
  decide +kernel

theorem lpqOrder10Cert2535_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2535 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2535_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2535.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2535 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2535 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2535 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2535 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2535 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2535 lpqOrder10Cert2535_semantic_valid) s

theorem lpqOrder10Cert2535_real_primal_bound (x : Fin lpqOrder10Cert2535.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2535 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2535 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2535 lpqOrder10Cert2535_valid x h

def lpqOrder10Cert2536 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6686,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 9, 0, 0, 3, 1, 0, 6, 1, 8, 9, 8, 0, 1, 2, 1, 1, 9, 8, 2, 7, 8, 0, 1, 2, 2, 3, 9, 9, 7, 3, 9, 0, 0, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 6, 8, 9, 9, 5, 0, 3, 1, 0, 6, 6, 8, 9, 9, 0, 6, 3, 1, 0, 9, 8, 7, 7, 8, 0, 1, 7, 2, 3, 6, 8, 8, 9, 8, 0, 1, 2, 8, 1, 9, 9, 8, 9, 9, 0, 0, 3, 1, 9],
  demands := [(0, 2), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2536_valid : lpqSparseCertificateCheck lpqOrder10Cert2536 = true := by
  decide +kernel

theorem lpqOrder10Cert2536_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2536 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2536_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2536.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2536 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2536 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2536 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2536 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2536 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2536 lpqOrder10Cert2536_semantic_valid) s

theorem lpqOrder10Cert2536_real_primal_bound (x : Fin lpqOrder10Cert2536.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2536 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2536 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2536 lpqOrder10Cert2536_valid x h

def lpqOrder10Cert2537 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6687,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 1, 0, 6, 1, 8, 9, 8, 0, 1, 2, 1, 0, 9, 8, 2, 7, 8, 0, 1, 2, 2, 2, 9, 8, 7, 3, 9, 0, 0, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 1, 0, 6, 6, 9, 9, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 7, 8, 0, 1, 2, 8, 2, 9, 6, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(1, 3), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2537_valid : lpqSparseCertificateCheck lpqOrder10Cert2537 = true := by
  decide +kernel

theorem lpqOrder10Cert2537_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2537 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2537_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2537.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2537 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2537 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2537 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2537 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2537 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2537 lpqOrder10Cert2537_semantic_valid) s

theorem lpqOrder10Cert2537_real_primal_bound (x : Fin lpqOrder10Cert2537.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2537 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2537 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2537 lpqOrder10Cert2537_valid x h

def lpqOrder10Cert2538 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6688,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 6, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 2, 1, 1, 6, 1, 8, 9, 8, 0, 1, 2, 1, 1, 6, 8, 2, 7, 8, 0, 1, 2, 2, 2, 6, 9, 7, 3, 9, 0, 1, 3, 2, 3, 6, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 6, 8, 9, 8, 5, 0, 2, 1, 1, 6, 6, 8, 9, 8, 0, 6, 2, 1, 1, 6, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 9, 8, 0, 1, 2, 8, 1, 6, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2538_valid : lpqSparseCertificateCheck lpqOrder10Cert2538 = true := by
  decide +kernel

theorem lpqOrder10Cert2538_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2538 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2538_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2538.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2538 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2538 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2538 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2538 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2538 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2538 lpqOrder10Cert2538_semantic_valid) s

theorem lpqOrder10Cert2538_real_primal_bound (x : Fin lpqOrder10Cert2538.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2538 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2538 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2538 lpqOrder10Cert2538_valid x h

def lpqOrder10Cert2539 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6689,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 1, 0, 6, 1, 8, 9, 8, 0, 1, 2, 1, 1, 9, 8, 2, 7, 8, 0, 1, 2, 2, 2, 9, 9, 7, 3, 9, 0, 0, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 1, 0, 6, 6, 9, 9, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 9, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 2, 1, 9],
  demands := [(5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2539_valid : lpqSparseCertificateCheck lpqOrder10Cert2539 = true := by
  decide +kernel

theorem lpqOrder10Cert2539_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2539 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2539_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2539.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2539 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2539 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2539 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2539 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2539 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2539 lpqOrder10Cert2539_semantic_valid) s

theorem lpqOrder10Cert2539_real_primal_bound (x : Fin lpqOrder10Cert2539.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2539 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2539 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2539 lpqOrder10Cert2539_valid x h

def lpqOrder10Cert2540 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6712,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 7, 9, 0, 2, 0, 0, 6, 1, 8, 9, 7, 9, 1, 2, 1, 0, 8, 8, 2, 7, 7, 9, 0, 2, 2, 3, 9, 8, 7, 3, 7, 9, 0, 3, 2, 3, 8, 8, 7, 7, 4, 9, 0, 4, 2, 3, 9, 6, 8, 9, 7, 5, 0, 3, 0, 5, 6, 6, 8, 9, 7, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 9, 0, 7, 2, 3, 8, 8, 8, 9, 7, 9, 0, 2, 8, 0, 9, 6, 8, 9, 7, 9, 0, 3, 0, 9],
  demands := [(0, 4), (1, 3), (1, 4), (1, 5), (2, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (78, ((25 : ℚ) / (2 : ℚ))), (348, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2540_valid : lpqSparseCertificateCheck lpqOrder10Cert2540 = true := by
  decide +kernel

theorem lpqOrder10Cert2540_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2540 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2540_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2540.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2540 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2540 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2540 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2540 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2540 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2540 lpqOrder10Cert2540_semantic_valid) s

theorem lpqOrder10Cert2540_real_primal_bound (x : Fin lpqOrder10Cert2540.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2540 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2540 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2540 lpqOrder10Cert2540_valid x h

def lpqOrder10Cert2541 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6715,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 2, 0, 1, 6, 1, 8, 9, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 9, 7, 3, 9, 0, 1, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 6, 8, 9, 8, 5, 0, 2, 0, 1, 6, 6, 8, 9, 8, 0, 6, 2, 0, 1, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 9, 8, 0, 0, 2, 8, 1, 6, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 3), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2541_valid : lpqSparseCertificateCheck lpqOrder10Cert2541 = true := by
  decide +kernel

theorem lpqOrder10Cert2541_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2541 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2541_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2541.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2541 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2541 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2541 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2541 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2541 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2541 lpqOrder10Cert2541_semantic_valid) s

theorem lpqOrder10Cert2541_real_primal_bound (x : Fin lpqOrder10Cert2541.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2541 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2541 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2541 lpqOrder10Cert2541_valid x h

def lpqOrder10Cert2542 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6716,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 2, 0, 0, 6, 1, 8, 9, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 9, 9, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 6, 8, 9, 8, 5, 0, 2, 0, 0, 6, 6, 8, 9, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 9, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2542_valid : lpqSparseCertificateCheck lpqOrder10Cert2542 = true := by
  decide +kernel

theorem lpqOrder10Cert2542_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2542 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2542_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2542.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2542 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2542 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2542 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2542 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2542 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2542 lpqOrder10Cert2542_semantic_valid) s

theorem lpqOrder10Cert2542_real_primal_bound (x : Fin lpqOrder10Cert2542.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2542 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2542 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2542 lpqOrder10Cert2542_valid x h

def lpqOrder10Cert2543 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6726,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 2, 4, 1, 1, 3, 5, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 9, 0, 0, 2, 0, 2, 6, 1, 8, 7, 9, 0, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 9, 9, 4, 0, 0, 2, 2, 4, 5, 6, 8, 7, 9, 5, 0, 2, 0, 2, 6, 6, 8, 7, 9, 0, 6, 2, 0, 2, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 7, 9, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2543_valid : lpqSparseCertificateCheck lpqOrder10Cert2543 = true := by
  decide +kernel

theorem lpqOrder10Cert2543_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2543 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2543_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2543.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2543 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2543 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2543 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2543 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2543 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2543 lpqOrder10Cert2543_semantic_valid) s

theorem lpqOrder10Cert2543_real_primal_bound (x : Fin lpqOrder10Cert2543.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2543 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2543 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2543 lpqOrder10Cert2543_valid x h

end Erdos23
