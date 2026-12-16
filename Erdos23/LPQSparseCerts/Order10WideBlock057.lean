module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2736 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7664,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 2, 9, 9, 9, 8, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2736_valid : lpqSparseCertificateCheck lpqOrder10Cert2736 = true := by
  decide +kernel

theorem lpqOrder10Cert2736_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2736 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2736_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2736.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2736 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2736 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2736 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2736 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2736 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2736 lpqOrder10Cert2736_semantic_valid) s

theorem lpqOrder10Cert2736_real_primal_bound (x : Fin lpqOrder10Cert2736.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2736 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2736 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2736 lpqOrder10Cert2736_valid x h

def lpqOrder10Cert2737 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7665,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 8, 0, 1, 3, 1, 2, 8, 8, 8, 7, 4, 0, 0, 1, 4, 4, 5, 6, 8, 7, 8, 5, 0, 1, 0, 0, 6, 6, 8, 7, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 8, 7, 8, 0, 0, 1, 8, 0, 9, 6, 9, 7, 9, 0, 0, 2, 0, 9],
  demands := [(0, 3), (3, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2737_valid : lpqSparseCertificateCheck lpqOrder10Cert2737 = true := by
  decide +kernel

theorem lpqOrder10Cert2737_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2737 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2737_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2737.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2737 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2737 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2737 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2737 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2737 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2737 lpqOrder10Cert2737_semantic_valid) s

theorem lpqOrder10Cert2737_real_primal_bound (x : Fin lpqOrder10Cert2737.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2737 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2737 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2737 lpqOrder10Cert2737_valid x h

def lpqOrder10Cert2738 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7666,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 2, 1, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 0, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 8, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2738_valid : lpqSparseCertificateCheck lpqOrder10Cert2738 = true := by
  decide +kernel

theorem lpqOrder10Cert2738_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2738 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2738_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2738.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2738 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2738 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2738 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2738 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2738 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2738 lpqOrder10Cert2738_semantic_valid) s

theorem lpqOrder10Cert2738_real_primal_bound (x : Fin lpqOrder10Cert2738.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2738 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2738 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2738 lpqOrder10Cert2738_valid x h

def lpqOrder10Cert2739 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7674,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 3, 1, 2, 2, 2, 4, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 7, 7, 9, 3, 8, 0, 1, 3, 0, 3, 8, 8, 8, 7, 4, 0, 1, 0, 4, 0, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 8, 0, 2, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2739_valid : lpqSparseCertificateCheck lpqOrder10Cert2739 = true := by
  decide +kernel

theorem lpqOrder10Cert2739_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2739 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2739_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2739.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2739 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2739 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2739 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2739 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2739 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2739 lpqOrder10Cert2739_semantic_valid) s

theorem lpqOrder10Cert2739_real_primal_bound (x : Fin lpqOrder10Cert2739.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2739 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2739 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2739 lpqOrder10Cert2739_valid x h

def lpqOrder10Cert2740 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7675,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 9, 6, 2, 9, 8, 0, 2, 1, 1, 2, 7, 7, 9, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 0, 5, 7, 9, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 9, 7, 8, 0, 1, 7, 0, 0, 8, 8, 9, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 8, 0, 2, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2740_valid : lpqSparseCertificateCheck lpqOrder10Cert2740 = true := by
  decide +kernel

theorem lpqOrder10Cert2740_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2740 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2740_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2740.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2740 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2740 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2740 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2740 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2740 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2740 lpqOrder10Cert2740_semantic_valid) s

theorem lpqOrder10Cert2740_real_primal_bound (x : Fin lpqOrder10Cert2740.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2740 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2740 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2740 lpqOrder10Cert2740_valid x h

def lpqOrder10Cert2741 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7676,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 3, 1, 3, 3, 3, 5, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 8, 0, 1, 0, 1, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 2, 5, 7, 9, 7, 8, 5, 1, 0, 1, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 9, 7, 8, 0, 1, 7, 1, 0, 7, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 7, 9, 9, 8, 0, 2, 0, 2, 9],
  demands := [(0, 4), (5, 6), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2741_valid : lpqSparseCertificateCheck lpqOrder10Cert2741 = true := by
  decide +kernel

theorem lpqOrder10Cert2741_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2741 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2741_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2741.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2741 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2741 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2741 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2741 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2741 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2741 lpqOrder10Cert2741_semantic_valid) s

theorem lpqOrder10Cert2741_real_primal_bound (x : Fin lpqOrder10Cert2741.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2741 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2741 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2741 lpqOrder10Cert2741_valid x h

def lpqOrder10Cert2742 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7677,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 0, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 8, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2742_valid : lpqSparseCertificateCheck lpqOrder10Cert2742 = true := by
  decide +kernel

theorem lpqOrder10Cert2742_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2742 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2742_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2742.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2742 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2742 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2742 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2742 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2742 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2742 lpqOrder10Cert2742_semantic_valid) s

theorem lpqOrder10Cert2742_real_primal_bound (x : Fin lpqOrder10Cert2742.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2742 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2742 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2742 lpqOrder10Cert2742_valid x h

def lpqOrder10Cert2743 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7684,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 2, 0, 0, 6, 1, 8, 9, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 0, 2, 2, 3, 9, 9, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 6, 8, 9, 8, 5, 0, 2, 0, 0, 6, 6, 8, 9, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 3, 8, 8, 8, 9, 8, 0, 0, 2, 8, 0, 9, 9, 8, 9, 9, 0, 0, 3, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2743_valid : lpqSparseCertificateCheck lpqOrder10Cert2743 = true := by
  decide +kernel

theorem lpqOrder10Cert2743_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2743 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2743_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2743.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2743 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2743 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2743 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2743 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2743 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2743 lpqOrder10Cert2743_semantic_valid) s

theorem lpqOrder10Cert2743_real_primal_bound (x : Fin lpqOrder10Cert2743.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2743 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2743 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2743 lpqOrder10Cert2743_valid x h

def lpqOrder10Cert2744 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7685,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 9, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 0, 7, 9, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 9, 8, 0, 6, 0, 1, 1, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2744_valid : lpqSparseCertificateCheck lpqOrder10Cert2744 = true := by
  decide +kernel

theorem lpqOrder10Cert2744_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2744 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2744_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2744.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2744 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2744 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2744 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2744 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2744 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2744 lpqOrder10Cert2744_semantic_valid) s

theorem lpqOrder10Cert2744_real_primal_bound (x : Fin lpqOrder10Cert2744.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2744 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2744 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2744 lpqOrder10Cert2744_valid x h

def lpqOrder10Cert2745 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7687,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 7), (7, 8), (7, 9)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 3, 1, 2, 1, 2, 2, 3, 0, 2, 3, 2, 2, 1, 2, 1, 3, 3, 2, 0, 3, 2, 2, 1, 2, 3, 1, 2, 3, 3, 0, 3, 3, 2, 1, 2, 2, 3, 2, 2, 3, 0, 2, 3, 2, 1, 1, 1, 2, 2, 3, 2, 0, 3, 2, 1, 1, 2, 1, 1, 2, 3, 3, 0, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 0, 1, 1, 2, 1, 3, 2, 1, 1, 2, 1, 0, 2, 2, 3, 1, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 8, 9, 7, 8, 0, 7, 0, 5, 5, 7, 1, 6, 7, 8, 8, 1, 6, 1, 2, 7, 6, 2, 7, 9, 9, 2, 6, 1, 2, 7, 6, 6, 3, 8, 0, 7, 3, 7, 7, 5, 8, 9, 7, 4, 8, 1, 8, 4, 4, 5, 8, 9, 7, 8, 5, 7, 0, 5, 5, 7, 6, 6, 7, 8, 8, 6, 6, 1, 2, 7, 6, 6, 7, 8, 0, 7, 7, 7, 7, 5, 8, 6, 7, 8, 8, 1, 8, 8, 4, 5, 6, 9, 7, 9, 9, 2, 9, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2745_valid : lpqSparseCertificateCheck lpqOrder10Cert2745 = true := by
  decide +kernel

theorem lpqOrder10Cert2745_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2745 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2745_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2745.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2745 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2745 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2745 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2745 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2745 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2745 lpqOrder10Cert2745_semantic_valid) s

theorem lpqOrder10Cert2745_real_primal_bound (x : Fin lpqOrder10Cert2745.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2745 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2745 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2745 lpqOrder10Cert2745_valid x h

def lpqOrder10Cert2746 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7688,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 8, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2746_valid : lpqSparseCertificateCheck lpqOrder10Cert2746 = true := by
  decide +kernel

theorem lpqOrder10Cert2746_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2746 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2746_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2746.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2746 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2746 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2746 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2746 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2746 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2746 lpqOrder10Cert2746_semantic_valid) s

theorem lpqOrder10Cert2746_real_primal_bound (x : Fin lpqOrder10Cert2746.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2746 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2746 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2746 lpqOrder10Cert2746_valid x h

def lpqOrder10Cert2747 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7692,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (4, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 3, 1, 2, 4, 2, 4, 0, 3, 3, 3, 1, 3, 2, 3, 3, 3, 3, 0, 4, 2, 2, 4, 1, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 4, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 3, 1, 1, 3, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 0, 6, 5, 1, 8, 7, 9, 1, 0, 1, 1, 7, 6, 8, 2, 7, 9, 0, 2, 9, 2, 6, 5, 7, 8, 3, 9, 1, 9, 3, 1, 7, 6, 7, 6, 7, 4, 0, 9, 9, 0, 4, 5, 5, 6, 7, 9, 5, 0, 1, 0, 6, 6, 5, 6, 7, 9, 0, 6, 9, 0, 6, 5, 7, 8, 7, 9, 1, 9, 7, 1, 7, 8, 8, 8, 7, 9, 0, 0, 1, 8, 6, 6, 7, 6, 7, 9, 0, 9, 9, 0, 9],
  demands := [(0, 3), (2, 3), (4, 5), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2747_valid : lpqSparseCertificateCheck lpqOrder10Cert2747 = true := by
  decide +kernel

theorem lpqOrder10Cert2747_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2747 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2747_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2747.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2747 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2747 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2747 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2747 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2747 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2747 lpqOrder10Cert2747_semantic_valid) s

theorem lpqOrder10Cert2747_real_primal_bound (x : Fin lpqOrder10Cert2747.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2747 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2747 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2747 lpqOrder10Cert2747_valid x h

def lpqOrder10Cert2748 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7693,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 9, 0, 1, 3, 3, 0, 9, 7, 9, 7, 4, 0, 2, 0, 0, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 2, 7, 7, 8, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 7, 9, 7, 9, 0, 2, 0, 0, 9],
  demands := [(1, 4), (3, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2748_valid : lpqSparseCertificateCheck lpqOrder10Cert2748 = true := by
  decide +kernel

theorem lpqOrder10Cert2748_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2748 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2748_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2748.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2748 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2748 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2748 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2748 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2748 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2748 lpqOrder10Cert2748_semantic_valid) s

theorem lpqOrder10Cert2748_real_primal_bound (x : Fin lpqOrder10Cert2748.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2748 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2748 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2748 lpqOrder10Cert2748_valid x h

def lpqOrder10Cert2749 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7694,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 2, 3, 1, 3, 3, 1, 2, 2, 4, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 9, 6, 2, 7, 9, 0, 2, 1, 1, 2, 7, 7, 9, 3, 8, 0, 1, 3, 3, 0, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 9, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 9, 7, 8, 0, 1, 7, 0, 0, 8, 8, 9, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 7, 9, 0, 2, 0, 0, 9],
  demands := [(2, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2749_valid : lpqSparseCertificateCheck lpqOrder10Cert2749 = true := by
  decide +kernel

theorem lpqOrder10Cert2749_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2749 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2749_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2749.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2749 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2749 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2749 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2749 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2749 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2749 lpqOrder10Cert2749_semantic_valid) s

theorem lpqOrder10Cert2749_real_primal_bound (x : Fin lpqOrder10Cert2749.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2749 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2749 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2749 lpqOrder10Cert2749_valid x h

def lpqOrder10Cert2750 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7695,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 9, 0, 1, 0, 1, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 0, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 9, 7, 9, 5, 1, 0, 1, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 9, 7, 9, 0, 1, 7, 1, 0, 7, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 7, 9, 7, 9, 0, 2, 0, 2, 9],
  demands := [(5, 6), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2750_valid : lpqSparseCertificateCheck lpqOrder10Cert2750 = true := by
  decide +kernel

theorem lpqOrder10Cert2750_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2750 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2750_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2750.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2750 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2750 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2750 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2750 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2750 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2750 lpqOrder10Cert2750_semantic_valid) s

theorem lpqOrder10Cert2750_real_primal_bound (x : Fin lpqOrder10Cert2750.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2750 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2750 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2750 lpqOrder10Cert2750_valid x h

def lpqOrder10Cert2751 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7696,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 0, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 2, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 7, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2751_valid : lpqSparseCertificateCheck lpqOrder10Cert2751 = true := by
  decide +kernel

theorem lpqOrder10Cert2751_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2751 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2751_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2751.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2751 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2751 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2751 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2751 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2751 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2751 lpqOrder10Cert2751_semantic_valid) s

theorem lpqOrder10Cert2751_real_primal_bound (x : Fin lpqOrder10Cert2751.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2751 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2751 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2751 lpqOrder10Cert2751_valid x h

def lpqOrder10Cert2752 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7705,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 9, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2752_valid : lpqSparseCertificateCheck lpqOrder10Cert2752 = true := by
  decide +kernel

theorem lpqOrder10Cert2752_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2752 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2752_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2752.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2752 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2752 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2752 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2752 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2752 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2752 lpqOrder10Cert2752_semantic_valid) s

theorem lpqOrder10Cert2752_real_primal_bound (x : Fin lpqOrder10Cert2752.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2752 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2752 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2752 lpqOrder10Cert2752_valid x h

def lpqOrder10Cert2753 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7706,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 9, 0, 1, 3, 3, 0, 9, 9, 9, 7, 4, 0, 1, 0, 0, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 8, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2753_valid : lpqSparseCertificateCheck lpqOrder10Cert2753 = true := by
  decide +kernel

theorem lpqOrder10Cert2753_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2753 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2753_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2753.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2753 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2753 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2753 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2753 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2753 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2753 lpqOrder10Cert2753_semantic_valid) s

theorem lpqOrder10Cert2753_real_primal_bound (x : Fin lpqOrder10Cert2753.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2753 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2753 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2753 lpqOrder10Cert2753_valid x h

def lpqOrder10Cert2754 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7707,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 7, 7, 9, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2754_valid : lpqSparseCertificateCheck lpqOrder10Cert2754 = true := by
  decide +kernel

theorem lpqOrder10Cert2754_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2754 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2754_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2754.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2754 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2754 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2754 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2754 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2754 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2754 lpqOrder10Cert2754_semantic_valid) s

theorem lpqOrder10Cert2754_real_primal_bound (x : Fin lpqOrder10Cert2754.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2754 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2754 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2754 lpqOrder10Cert2754_valid x h

def lpqOrder10Cert2755 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7712,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 1, 7, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 9, 8, 9, 4, 0, 1, 0, 0, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 8, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2755_valid : lpqSparseCertificateCheck lpqOrder10Cert2755 = true := by
  decide +kernel

theorem lpqOrder10Cert2755_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2755 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2755_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2755.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2755 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2755 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2755 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2755 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2755 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2755 lpqOrder10Cert2755_semantic_valid) s

theorem lpqOrder10Cert2755_real_primal_bound (x : Fin lpqOrder10Cert2755.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2755 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2755 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2755 lpqOrder10Cert2755_valid x h

def lpqOrder10Cert2756 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7713,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 9, 6, 2, 9, 9, 0, 2, 1, 1, 2, 7, 7, 9, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 9, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 9, 7, 8, 0, 1, 7, 0, 0, 8, 8, 9, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2756_valid : lpqSparseCertificateCheck lpqOrder10Cert2756 = true := by
  decide +kernel

theorem lpqOrder10Cert2756_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2756 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2756_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2756.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2756 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2756 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2756 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2756 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2756 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2756 lpqOrder10Cert2756_semantic_valid) s

theorem lpqOrder10Cert2756_real_primal_bound (x : Fin lpqOrder10Cert2756.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2756 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2756 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2756 lpqOrder10Cert2756_valid x h

def lpqOrder10Cert2757 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7717,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 2, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 2, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2757_valid : lpqSparseCertificateCheck lpqOrder10Cert2757 = true := by
  decide +kernel

theorem lpqOrder10Cert2757_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2757 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2757_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2757.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2757 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2757 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2757 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2757 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2757 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2757 lpqOrder10Cert2757_semantic_valid) s

theorem lpqOrder10Cert2757_real_primal_bound (x : Fin lpqOrder10Cert2757.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2757 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2757 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2757 lpqOrder10Cert2757_valid x h

def lpqOrder10Cert2758 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7722,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 2, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 9, 0, 6, 1, 2, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 7, 8, 8, 8, 0, 2, 0, 8, 2, 7, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2758_valid : lpqSparseCertificateCheck lpqOrder10Cert2758 = true := by
  decide +kernel

theorem lpqOrder10Cert2758_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2758 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2758_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2758.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2758 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2758 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2758 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2758 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2758 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2758 lpqOrder10Cert2758_semantic_valid) s

theorem lpqOrder10Cert2758_real_primal_bound (x : Fin lpqOrder10Cert2758.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2758 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2758 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2758 lpqOrder10Cert2758_valid x h

def lpqOrder10Cert2759 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7723,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 9, 7, 9, 0, 1, 0, 1, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 9, 7, 9, 5, 1, 0, 1, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 9, 7, 9, 0, 1, 7, 1, 0, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2759_valid : lpqSparseCertificateCheck lpqOrder10Cert2759 = true := by
  decide +kernel

theorem lpqOrder10Cert2759_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2759 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2759_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2759.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2759 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2759 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2759 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2759 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2759 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2759 lpqOrder10Cert2759_semantic_valid) s

theorem lpqOrder10Cert2759_real_primal_bound (x : Fin lpqOrder10Cert2759.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2759 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2759 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2759 lpqOrder10Cert2759_valid x h

def lpqOrder10Cert2760 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7728,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2760_valid : lpqSparseCertificateCheck lpqOrder10Cert2760 = true := by
  decide +kernel

theorem lpqOrder10Cert2760_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2760 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2760_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2760.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2760 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2760 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2760 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2760 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2760 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2760 lpqOrder10Cert2760_semantic_valid) s

theorem lpqOrder10Cert2760_real_primal_bound (x : Fin lpqOrder10Cert2760.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2760 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2760 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2760 lpqOrder10Cert2760_valid x h

def lpqOrder10Cert2761 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7811,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 3, 5, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 7, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 0, 0, 8, 8, 8, 7, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 7, 8, 0, 6, 0, 1, 1, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(1, 3), (3, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2761_valid : lpqSparseCertificateCheck lpqOrder10Cert2761 = true := by
  decide +kernel

theorem lpqOrder10Cert2761_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2761 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2761_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2761.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2761 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2761 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2761 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2761 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2761 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2761 lpqOrder10Cert2761_semantic_valid) s

theorem lpqOrder10Cert2761_real_primal_bound (x : Fin lpqOrder10Cert2761.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2761 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2761 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2761 lpqOrder10Cert2761_valid x h

def lpqOrder10Cert2762 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7812,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 7, 9, 0, 1, 1, 1, 0, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 3, 2, 9, 6, 9, 8, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 7, 9, 0, 1, 7, 1, 2, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 6, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (3, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2762_valid : lpqSparseCertificateCheck lpqOrder10Cert2762 = true := by
  decide +kernel

theorem lpqOrder10Cert2762_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2762 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2762_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2762.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2762 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2762 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2762 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2762 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2762 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2762 lpqOrder10Cert2762_semantic_valid) s

theorem lpqOrder10Cert2762_real_primal_bound (x : Fin lpqOrder10Cert2762.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2762 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2762 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2762 lpqOrder10Cert2762_valid x h

def lpqOrder10Cert2763 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7813,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 2, 1, 1, 3, 5, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 2, 0, 0, 6, 1, 8, 7, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 8, 0, 0, 3, 2, 2, 8, 8, 8, 7, 4, 0, 0, 2, 4, 4, 5, 6, 8, 7, 8, 5, 0, 2, 0, 0, 6, 6, 8, 7, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 7, 8, 0, 0, 2, 8, 0, 9, 9, 9, 7, 9, 0, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2763_valid : lpqSparseCertificateCheck lpqOrder10Cert2763 = true := by
  decide +kernel

theorem lpqOrder10Cert2763_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2763 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2763_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2763.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2763 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2763 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2763 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2763 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2763 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2763 lpqOrder10Cert2763_semantic_valid) s

theorem lpqOrder10Cert2763_real_primal_bound (x : Fin lpqOrder10Cert2763.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2763 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2763 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2763 lpqOrder10Cert2763_valid x h

def lpqOrder10Cert2764 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7814,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 1, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2764_valid : lpqSparseCertificateCheck lpqOrder10Cert2764 = true := by
  decide +kernel

theorem lpqOrder10Cert2764_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2764 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2764_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2764.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2764 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2764 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2764 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2764 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2764 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2764 lpqOrder10Cert2764_semantic_valid) s

theorem lpqOrder10Cert2764_real_primal_bound (x : Fin lpqOrder10Cert2764.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2764 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2764 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2764 lpqOrder10Cert2764_valid x h

def lpqOrder10Cert2765 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7824,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 3, 9, 6, 9, 9, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2765_valid : lpqSparseCertificateCheck lpqOrder10Cert2765 = true := by
  decide +kernel

theorem lpqOrder10Cert2765_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2765 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2765_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2765.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2765 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2765 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2765 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2765 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2765 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2765 lpqOrder10Cert2765_semantic_valid) s

theorem lpqOrder10Cert2765_real_primal_bound (x : Fin lpqOrder10Cert2765.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2765 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2765 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2765 lpqOrder10Cert2765_valid x h

def lpqOrder10Cert2766 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7825,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 0, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 3, 9, 8, 9, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 7, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 0, 7, 8, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 8, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2766_valid : lpqSparseCertificateCheck lpqOrder10Cert2766 = true := by
  decide +kernel

theorem lpqOrder10Cert2766_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2766 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2766_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2766.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2766 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2766 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2766 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2766 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2766 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2766 lpqOrder10Cert2766_semantic_valid) s

theorem lpqOrder10Cert2766_real_primal_bound (x : Fin lpqOrder10Cert2766.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2766 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2766 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2766 lpqOrder10Cert2766_valid x h

def lpqOrder10Cert2767 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7827,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 0, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 8, 9, 8, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2767_valid : lpqSparseCertificateCheck lpqOrder10Cert2767 = true := by
  decide +kernel

theorem lpqOrder10Cert2767_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2767 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2767_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2767.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2767 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2767 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2767 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2767 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2767 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2767 lpqOrder10Cert2767_semantic_valid) s

theorem lpqOrder10Cert2767_real_primal_bound (x : Fin lpqOrder10Cert2767.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2767 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2767 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2767 lpqOrder10Cert2767_valid x h

def lpqOrder10Cert2768 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7828,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 7, 8, 8, 4, 0, 2, 0, 4, 2, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 2, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 7, 8, 8, 8, 0, 2, 0, 8, 2, 7, 9, 9, 9, 8, 0, 1, 1, 2, 9],
  demands := [(1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2768_valid : lpqSparseCertificateCheck lpqOrder10Cert2768 = true := by
  decide +kernel

theorem lpqOrder10Cert2768_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2768 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2768_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2768.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2768 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2768 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2768 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2768 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2768 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2768 lpqOrder10Cert2768_semantic_valid) s

theorem lpqOrder10Cert2768_real_primal_bound (x : Fin lpqOrder10Cert2768.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2768 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2768 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2768 lpqOrder10Cert2768_valid x h

def lpqOrder10Cert2769 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7829,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 1, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2769_valid : lpqSparseCertificateCheck lpqOrder10Cert2769 = true := by
  decide +kernel

theorem lpqOrder10Cert2769_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2769 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2769_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2769.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2769 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2769 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2769 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2769 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2769 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2769 lpqOrder10Cert2769_semantic_valid) s

theorem lpqOrder10Cert2769_real_primal_bound (x : Fin lpqOrder10Cert2769.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2769 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2769 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2769 lpqOrder10Cert2769_valid x h

def lpqOrder10Cert2770 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7834,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 2, 0, 0, 6, 1, 8, 9, 8, 0, 1, 2, 1, 0, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 9, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 6, 8, 9, 8, 5, 0, 2, 0, 0, 6, 6, 8, 9, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 9, 8, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2770_valid : lpqSparseCertificateCheck lpqOrder10Cert2770 = true := by
  decide +kernel

theorem lpqOrder10Cert2770_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2770 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2770_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2770.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2770 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2770 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2770 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2770 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2770 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2770 lpqOrder10Cert2770_semantic_valid) s

theorem lpqOrder10Cert2770_real_primal_bound (x : Fin lpqOrder10Cert2770.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2770 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2770 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2770 lpqOrder10Cert2770_valid x h

def lpqOrder10Cert2771 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7835,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 0, 0, 8, 1, 8, 7, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 8, 7, 7, 8, 5, 1, 0, 0, 0, 8, 6, 8, 7, 8, 0, 6, 0, 1, 0, 7, 8, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 8, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 3), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2771_valid : lpqSparseCertificateCheck lpqOrder10Cert2771 = true := by
  decide +kernel

theorem lpqOrder10Cert2771_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2771 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2771_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2771.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2771 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2771 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2771 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2771 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2771 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2771 lpqOrder10Cert2771_semantic_valid) s

theorem lpqOrder10Cert2771_real_primal_bound (x : Fin lpqOrder10Cert2771.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2771 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2771 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2771 lpqOrder10Cert2771_valid x h

def lpqOrder10Cert2772 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7837,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9), (6, 7), (7, 8), (7, 9)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 3, 1, 2, 1, 2, 2, 3, 0, 2, 3, 2, 2, 1, 2, 1, 1, 3, 2, 0, 3, 2, 4, 1, 2, 1, 3, 2, 3, 3, 0, 3, 3, 2, 1, 2, 2, 3, 2, 2, 3, 0, 2, 3, 2, 1, 1, 1, 2, 4, 3, 2, 0, 3, 2, 3, 1, 2, 1, 1, 2, 3, 3, 0, 1, 2, 2, 1, 2, 2, 1, 2, 2, 1, 0, 1, 1, 2, 1, 1, 2, 1, 3, 2, 1, 0, 2, 2, 1, 3, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 9, 6, 7, 9, 0, 7, 0, 7, 5, 7, 1, 6, 7, 8, 9, 1, 6, 1, 1, 7, 6, 2, 7, 8, 9, 2, 6, 2, 1, 7, 6, 6, 3, 8, 0, 7, 3, 7, 7, 7, 8, 8, 7, 4, 9, 1, 8, 4, 4, 5, 9, 6, 7, 9, 5, 7, 0, 7, 5, 7, 6, 6, 7, 8, 9, 6, 6, 1, 1, 7, 6, 6, 7, 8, 0, 7, 7, 7, 7, 7, 8, 8, 7, 8, 9, 1, 8, 8, 1, 5, 9, 6, 7, 9, 9, 1, 9, 1, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2772_valid : lpqSparseCertificateCheck lpqOrder10Cert2772 = true := by
  decide +kernel

theorem lpqOrder10Cert2772_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2772 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2772_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2772.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2772 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2772 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2772 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2772 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2772 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2772 lpqOrder10Cert2772_semantic_valid) s

theorem lpqOrder10Cert2772_real_primal_bound (x : Fin lpqOrder10Cert2772.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2772 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2772 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2772 lpqOrder10Cert2772_valid x h

def lpqOrder10Cert2773 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7839,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 4, 4, 3, 1, 5, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 8, 8, 8, 0, 1, 2, 0, 0, 8, 6, 2, 7, 8, 0, 0, 2, 2, 2, 8, 6, 7, 3, 8, 0, 0, 3, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 6, 7, 7, 8, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2773_valid : lpqSparseCertificateCheck lpqOrder10Cert2773 = true := by
  decide +kernel

theorem lpqOrder10Cert2773_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2773 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2773_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2773.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2773 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2773 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2773 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2773 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2773 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2773 lpqOrder10Cert2773_semantic_valid) s

theorem lpqOrder10Cert2773_real_primal_bound (x : Fin lpqOrder10Cert2773.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2773 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2773 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2773 lpqOrder10Cert2773_valid x h

def lpqOrder10Cert2774 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7840,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 4, 4, 3, 1, 5, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 5, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 8, 8, 8, 0, 1, 2, 0, 0, 8, 6, 2, 7, 7, 0, 0, 2, 2, 2, 8, 6, 7, 3, 7, 0, 0, 3, 3, 3, 8, 6, 7, 7, 4, 0, 0, 4, 4, 2, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 6, 7, 7, 7, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 9, 8, 0, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2774_valid : lpqSparseCertificateCheck lpqOrder10Cert2774 = true := by
  decide +kernel

theorem lpqOrder10Cert2774_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2774 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2774_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2774.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2774 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2774 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2774 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2774 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2774 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2774 lpqOrder10Cert2774_semantic_valid) s

theorem lpqOrder10Cert2774_real_primal_bound (x : Fin lpqOrder10Cert2774.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2774 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2774 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2774 lpqOrder10Cert2774_valid x h

def lpqOrder10Cert2775 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7842,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 9, 0, 1, 1, 1, 1, 9, 6, 2, 7, 9, 0, 2, 2, 2, 2, 9, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 9, 0, 6, 1, 1, 1, 9, 7, 7, 7, 9, 0, 1, 7, 1, 1, 9, 8, 8, 8, 9, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2775_valid : lpqSparseCertificateCheck lpqOrder10Cert2775 = true := by
  decide +kernel

theorem lpqOrder10Cert2775_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2775 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2775_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2775.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2775 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2775 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2775 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2775 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2775 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2775 lpqOrder10Cert2775_semantic_valid) s

theorem lpqOrder10Cert2775_real_primal_bound (x : Fin lpqOrder10Cert2775.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2775 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2775 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2775 lpqOrder10Cert2775_valid x h

def lpqOrder10Cert2776 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7845,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 7, 9, 0, 2, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 1, 1, 8, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2776_valid : lpqSparseCertificateCheck lpqOrder10Cert2776 = true := by
  decide +kernel

theorem lpqOrder10Cert2776_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2776 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2776_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2776.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2776 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2776 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2776 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2776 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2776 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2776 lpqOrder10Cert2776_semantic_valid) s

theorem lpqOrder10Cert2776_real_primal_bound (x : Fin lpqOrder10Cert2776.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2776 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2776 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2776 lpqOrder10Cert2776_valid x h

def lpqOrder10Cert2777 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7848,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 1, 2, 2, 4, 0, 4, 3, 3, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 0, 1, 8, 8, 8, 7, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 7, 8, 0, 1, 0, 8, 1, 7, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(2, 3), (3, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2777_valid : lpqSparseCertificateCheck lpqOrder10Cert2777 = true := by
  decide +kernel

theorem lpqOrder10Cert2777_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2777 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2777_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2777.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2777 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2777 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2777 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2777 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2777 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2777 lpqOrder10Cert2777_semantic_valid) s

theorem lpqOrder10Cert2777_real_primal_bound (x : Fin lpqOrder10Cert2777.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2777 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2777 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2777 lpqOrder10Cert2777_valid x h

def lpqOrder10Cert2778 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7849,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (4, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 5, 3, 3, 3, 1, 4, 3, 3, 3, 5, 0, 4, 2, 2, 4, 1, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 3, 1, 1, 3, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 6, 5, 1, 7, 8, 9, 1, 0, 1, 1, 7, 6, 7, 2, 8, 9, 0, 2, 2, 0, 6, 8, 8, 6, 3, 9, 0, 0, 1, 3, 6, 6, 7, 6, 8, 4, 0, 9, 9, 0, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 6, 6, 5, 6, 8, 9, 0, 6, 2, 0, 6, 5, 7, 7, 8, 9, 1, 2, 7, 1, 7, 8, 8, 6, 8, 9, 0, 0, 1, 8, 6, 6, 7, 6, 8, 9, 0, 9, 9, 0, 9],
  demands := [(2, 3), (3, 9), (4, 5), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2778_valid : lpqSparseCertificateCheck lpqOrder10Cert2778 = true := by
  decide +kernel

theorem lpqOrder10Cert2778_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2778 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2778_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2778.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2778 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2778 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2778 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2778 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2778 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2778 lpqOrder10Cert2778_semantic_valid) s

theorem lpqOrder10Cert2778_real_primal_bound (x : Fin lpqOrder10Cert2778.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2778 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2778 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2778 lpqOrder10Cert2778_valid x h

def lpqOrder10Cert2779 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7850,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 1, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 9, 0, 1, 3, 3, 1, 7, 9, 9, 7, 4, 0, 1, 1, 1, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 1, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 8, 7, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 7, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (3, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2779_valid : lpqSparseCertificateCheck lpqOrder10Cert2779 = true := by
  decide +kernel

theorem lpqOrder10Cert2779_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2779 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2779_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2779.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2779 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2779 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2779 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2779 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2779 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2779 lpqOrder10Cert2779_semantic_valid) s

theorem lpqOrder10Cert2779_real_primal_bound (x : Fin lpqOrder10Cert2779.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2779 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2779 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2779 lpqOrder10Cert2779_valid x h

def lpqOrder10Cert2780 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7851,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 1, 8, 9, 8, 8, 4, 0, 2, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 9, 0, 6, 1, 2, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 7, 8, 8, 8, 0, 2, 0, 8, 2, 7, 9, 9, 7, 9, 0, 1, 1, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2780_valid : lpqSparseCertificateCheck lpqOrder10Cert2780 = true := by
  decide +kernel

theorem lpqOrder10Cert2780_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2780 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2780_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2780.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2780 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2780 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2780 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2780 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2780 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2780 lpqOrder10Cert2780_semantic_valid) s

theorem lpqOrder10Cert2780_real_primal_bound (x : Fin lpqOrder10Cert2780.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2780 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2780 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2780 lpqOrder10Cert2780_valid x h

def lpqOrder10Cert2781 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7852,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 3, 1, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2781_valid : lpqSparseCertificateCheck lpqOrder10Cert2781 = true := by
  decide +kernel

theorem lpqOrder10Cert2781_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2781 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2781_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2781.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2781 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2781 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2781 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2781 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2781 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2781 lpqOrder10Cert2781_semantic_valid) s

theorem lpqOrder10Cert2781_real_primal_bound (x : Fin lpqOrder10Cert2781.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2781 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2781 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2781 lpqOrder10Cert2781_valid x h

def lpqOrder10Cert2782 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7861,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2782_valid : lpqSparseCertificateCheck lpqOrder10Cert2782 = true := by
  decide +kernel

theorem lpqOrder10Cert2782_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2782 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2782_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2782.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2782 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2782 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2782 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2782 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2782 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2782 lpqOrder10Cert2782_semantic_valid) s

theorem lpqOrder10Cert2782_real_primal_bound (x : Fin lpqOrder10Cert2782.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2782 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2782 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2782 lpqOrder10Cert2782_valid x h

def lpqOrder10Cert2783 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7862,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 1, 4, 2, 4, 0, 4, 5, 3, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 2, 8, 7, 6, 3, 8, 0, 1, 3, 1, 1, 8, 8, 8, 7, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 1, 1, 8, 0, 9, 9, 9, 7, 9, 0, 1, 1, 0, 9],
  demands := [(0, 3), (2, 3), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(20, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2783_valid : lpqSparseCertificateCheck lpqOrder10Cert2783 = true := by
  decide +kernel

theorem lpqOrder10Cert2783_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2783 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2783_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2783.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2783 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2783 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2783 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2783 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2783 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2783 lpqOrder10Cert2783_semantic_valid) s

theorem lpqOrder10Cert2783_real_primal_bound (x : Fin lpqOrder10Cert2783.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2783 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2783 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2783 lpqOrder10Cert2783_valid x h

end Erdos23
