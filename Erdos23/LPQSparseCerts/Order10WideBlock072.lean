module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3456 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10096,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 7, 7, 8, 1, 2, 1, 1, 0, 7, 7, 2, 6, 8, 0, 2, 2, 2, 2, 7, 7, 6, 3, 8, 0, 3, 3, 3, 2, 8, 8, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 8, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 9, 7, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3456_valid : lpqSparseCertificateCheck lpqOrder10Cert3456 = true := by
  decide +kernel

theorem lpqOrder10Cert3456_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3456 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3456_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3456.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3456 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3456 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3456 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3456 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3456 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3456 lpqOrder10Cert3456_semantic_valid) s

theorem lpqOrder10Cert3456_real_primal_bound (x : Fin lpqOrder10Cert3456.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3456 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3456 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3456 lpqOrder10Cert3456_valid x h

def lpqOrder10Cert3457 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10097,
  edges := [(0, 4), (0, 5), (0, 8), (1, 5), (1, 6), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 4, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 4, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 4, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 5, 8, 8, 0, 0, 9, 2, 0, 4, 5, 1, 6, 8, 0, 1, 1, 2, 0, 5, 8, 6, 2, 7, 9, 1, 2, 2, 2, 6, 8, 6, 7, 3, 0, 0, 2, 3, 3, 6, 4, 5, 8, 8, 4, 0, 9, 2, 0, 4, 5, 5, 8, 8, 0, 5, 1, 2, 0, 5, 5, 6, 6, 7, 9, 1, 6, 2, 2, 6, 8, 6, 7, 7, 9, 1, 2, 7, 2, 6, 8, 5, 8, 8, 0, 0, 2, 2, 8, 4, 4, 5, 6, 8, 9, 9, 9, 2, 0, 9],
  demands := [(1, 3), (3, 9), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3457_valid : lpqSparseCertificateCheck lpqOrder10Cert3457 = true := by
  decide +kernel

theorem lpqOrder10Cert3457_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3457 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3457_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3457.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3457 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3457 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3457 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3457 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3457 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3457 lpqOrder10Cert3457_semantic_valid) s

theorem lpqOrder10Cert3457_real_primal_bound (x : Fin lpqOrder10Cert3457.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3457 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3457 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3457 lpqOrder10Cert3457_valid x h

def lpqOrder10Cert3458 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10098,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 1, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 6, 8, 0, 1, 0, 1, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 1, 7, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 7, 6, 8, 5, 1, 0, 1, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 6, 8, 0, 1, 7, 1, 1, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3458_valid : lpqSparseCertificateCheck lpqOrder10Cert3458 = true := by
  decide +kernel

theorem lpqOrder10Cert3458_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3458 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3458_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3458.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3458 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3458 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3458 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3458 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3458 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3458 lpqOrder10Cert3458_semantic_valid) s

theorem lpqOrder10Cert3458_real_primal_bound (x : Fin lpqOrder10Cert3458.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3458 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3458 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3458 lpqOrder10Cert3458_valid x h

def lpqOrder10Cert3459 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10099,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 4, 2, 1, 5, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 5, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 7, 1, 2, 1, 0, 0, 8, 5, 2, 6, 8, 0, 2, 0, 2, 2, 8, 5, 6, 3, 8, 0, 3, 0, 3, 2, 7, 7, 8, 8, 4, 0, 2, 4, 4, 4, 5, 5, 8, 8, 7, 5, 2, 0, 0, 0, 8, 5, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 8, 8, 7, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 9, 8, 9, 0, 2, 0, 0, 9],
  demands := [(1, 2), (1, 3), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(38, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3459_valid : lpqSparseCertificateCheck lpqOrder10Cert3459 = true := by
  decide +kernel

theorem lpqOrder10Cert3459_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3459 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3459_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3459.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3459 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3459 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3459 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3459 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3459 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3459 lpqOrder10Cert3459_semantic_valid) s

theorem lpqOrder10Cert3459_real_primal_bound (x : Fin lpqOrder10Cert3459.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3459 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3459 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3459 lpqOrder10Cert3459_valid x h

def lpqOrder10Cert3460 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10100,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 7, 0, 2, 0, 0, 1, 5, 1, 9, 8, 7, 1, 2, 1, 0, 1, 8, 9, 2, 6, 8, 0, 2, 0, 2, 2, 8, 9, 6, 3, 8, 0, 3, 0, 3, 2, 7, 7, 8, 8, 4, 0, 2, 4, 4, 4, 5, 5, 8, 8, 7, 5, 2, 0, 0, 1, 8, 9, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 8, 8, 7, 0, 2, 7, 0, 1, 8, 5, 8, 8, 8, 0, 2, 0, 8, 2, 5, 9, 9, 6, 9, 1, 2, 1, 2, 9],
  demands := [(1, 3), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3460_valid : lpqSparseCertificateCheck lpqOrder10Cert3460 = true := by
  decide +kernel

theorem lpqOrder10Cert3460_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3460 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3460_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3460.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3460 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3460 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3460 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3460 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3460 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3460 lpqOrder10Cert3460_semantic_valid) s

theorem lpqOrder10Cert3460_real_primal_bound (x : Fin lpqOrder10Cert3460.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3460 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3460 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3460 lpqOrder10Cert3460_valid x h

def lpqOrder10Cert3461 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10101,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 7, 1, 2, 1, 1, 0, 8, 8, 2, 6, 8, 0, 2, 0, 2, 2, 8, 8, 6, 3, 8, 0, 3, 0, 3, 2, 7, 7, 8, 8, 4, 0, 2, 4, 4, 4, 5, 5, 8, 8, 7, 5, 2, 0, 0, 0, 8, 8, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 8, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 9, 8, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3461_valid : lpqSparseCertificateCheck lpqOrder10Cert3461 = true := by
  decide +kernel

theorem lpqOrder10Cert3461_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3461 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3461_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3461.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3461 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3461 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3461 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3461 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3461 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3461 lpqOrder10Cert3461_semantic_valid) s

theorem lpqOrder10Cert3461_real_primal_bound (x : Fin lpqOrder10Cert3461.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3461 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3461 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3461 lpqOrder10Cert3461_valid x h

def lpqOrder10Cert3462 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10106,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 9, 7, 8, 1, 0, 1, 1, 6, 6, 2, 7, 7, 8, 2, 0, 2, 0, 7, 9, 6, 3, 7, 9, 0, 3, 0, 3, 7, 6, 6, 7, 4, 8, 0, 4, 0, 0, 8, 8, 8, 9, 7, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 7, 7, 8, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (2, 3), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3462_valid : lpqSparseCertificateCheck lpqOrder10Cert3462 = true := by
  decide +kernel

theorem lpqOrder10Cert3462_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3462 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3462_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3462.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3462 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3462 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3462 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3462 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3462 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3462 lpqOrder10Cert3462_semantic_valid) s

theorem lpqOrder10Cert3462_real_primal_bound (x : Fin lpqOrder10Cert3462.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3462 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3462 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3462 lpqOrder10Cert3462_valid x h

def lpqOrder10Cert3463 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10107,
  edges := [(0, 4), (0, 5), (0, 8), (1, 5), (1, 6), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 2, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 4, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 3, 1, 3, 0],
  parents := [0, 5, 8, 8, 0, 0, 1, 9, 0, 4, 5, 1, 6, 8, 0, 1, 1, 9, 0, 5, 8, 6, 2, 7, 9, 1, 2, 2, 2, 7, 8, 6, 7, 3, 9, 9, 2, 3, 3, 7, 4, 5, 8, 8, 4, 0, 1, 9, 0, 4, 5, 5, 8, 8, 0, 5, 1, 9, 0, 5, 5, 6, 6, 7, 0, 1, 6, 2, 2, 5, 8, 6, 7, 7, 9, 9, 2, 7, 2, 7, 8, 5, 8, 8, 0, 0, 2, 2, 8, 4, 4, 5, 7, 7, 9, 9, 1, 9, 0, 9],
  demands := [(1, 3), (4, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3463_valid : lpqSparseCertificateCheck lpqOrder10Cert3463 = true := by
  decide +kernel

theorem lpqOrder10Cert3463_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3463 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3463_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3463.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3463 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3463 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3463 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3463 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3463 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3463 lpqOrder10Cert3463_semantic_valid) s

theorem lpqOrder10Cert3463_real_primal_bound (x : Fin lpqOrder10Cert3463.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3463 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3463 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3463 lpqOrder10Cert3463_valid x h

def lpqOrder10Cert3464 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10108,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 1, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 1, 5, 1, 8, 8, 9, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 2, 8, 8, 6, 3, 7, 0, 3, 2, 3, 2, 7, 9, 7, 8, 4, 0, 2, 4, 0, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 1, 7, 8, 6, 6, 7, 0, 6, 2, 2, 2, 7, 5, 7, 8, 7, 0, 2, 7, 0, 2, 8, 8, 8, 8, 7, 0, 2, 0, 8, 1, 5, 9, 9, 8, 9, 1, 2, 2, 1, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3464_valid : lpqSparseCertificateCheck lpqOrder10Cert3464 = true := by
  decide +kernel

theorem lpqOrder10Cert3464_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3464 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3464_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3464.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3464 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3464 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3464 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3464 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3464 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3464 lpqOrder10Cert3464_semantic_valid) s

theorem lpqOrder10Cert3464_real_primal_bound (x : Fin lpqOrder10Cert3464.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3464 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3464 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3464 lpqOrder10Cert3464_valid x h

def lpqOrder10Cert3465 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10109,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 3, 4, 0, 3, 8, 1, 6, 6, 7, 0, 1, 1, 3, 1, 8, 6, 2, 6, 7, 0, 2, 2, 3, 1, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 6, 6, 8, 8, 5, 3, 4, 0, 3, 8, 6, 6, 6, 7, 0, 6, 1, 3, 1, 8, 7, 7, 6, 7, 0, 1, 7, 4, 1, 8, 6, 6, 8, 8, 0, 3, 4, 8, 3, 8, 9, 6, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3465_valid : lpqSparseCertificateCheck lpqOrder10Cert3465 = true := by
  decide +kernel

theorem lpqOrder10Cert3465_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3465 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3465_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3465.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3465 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3465 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3465 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3465 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3465 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3465 lpqOrder10Cert3465_semantic_valid) s

theorem lpqOrder10Cert3465_real_primal_bound (x : Fin lpqOrder10Cert3465.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3465 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3465 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3465 lpqOrder10Cert3465_valid x h

def lpqOrder10Cert3466 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10110,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 0, 1, 1, 0, 1, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 1, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 8, 7, 7, 9, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 7, 5, 1, 1, 0, 1, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 7, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3466_valid : lpqSparseCertificateCheck lpqOrder10Cert3466 = true := by
  decide +kernel

theorem lpqOrder10Cert3466_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3466 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3466_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3466.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3466 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3466 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3466 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3466 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3466 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3466 lpqOrder10Cert3466_semantic_valid) s

theorem lpqOrder10Cert3466_real_primal_bound (x : Fin lpqOrder10Cert3466.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3466 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3466 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3466 lpqOrder10Cert3466_valid x h

def lpqOrder10Cert3467 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10111,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 1, 5, 1, 9, 8, 8, 1, 3, 0, 1, 1, 7, 9, 2, 6, 7, 0, 2, 2, 3, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 2, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 1, 7, 9, 6, 6, 7, 0, 6, 2, 3, 2, 7, 5, 7, 8, 7, 0, 2, 7, 0, 2, 8, 8, 7, 8, 8, 0, 3, 0, 8, 1, 5, 9, 9, 8, 9, 1, 2, 2, 1, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3467_valid : lpqSparseCertificateCheck lpqOrder10Cert3467 = true := by
  decide +kernel

theorem lpqOrder10Cert3467_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3467 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3467_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3467.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3467 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3467 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3467 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3467 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3467 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3467 lpqOrder10Cert3467_semantic_valid) s

theorem lpqOrder10Cert3467_real_primal_bound (x : Fin lpqOrder10Cert3467.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3467 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3467 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3467 lpqOrder10Cert3467_valid x h

def lpqOrder10Cert3468 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10112,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 4, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 0, 5, 1, 8, 9, 8, 1, 2, 0, 1, 0, 7, 8, 2, 6, 7, 0, 2, 2, 2, 3, 9, 8, 6, 3, 9, 0, 3, 2, 2, 3, 7, 8, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 2, 3, 7, 5, 7, 9, 7, 0, 2, 7, 0, 0, 8, 8, 8, 9, 8, 0, 2, 0, 8, 0, 9, 5, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3468_valid : lpqSparseCertificateCheck lpqOrder10Cert3468 = true := by
  decide +kernel

theorem lpqOrder10Cert3468_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3468 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3468_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3468.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3468 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3468 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3468 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3468 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3468 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3468 lpqOrder10Cert3468_semantic_valid) s

theorem lpqOrder10Cert3468_real_primal_bound (x : Fin lpqOrder10Cert3468.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3468 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3468 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3468 lpqOrder10Cert3468_valid x h

def lpqOrder10Cert3469 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10113,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 1, 5, 1, 8, 8, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 2, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 1, 7, 8, 6, 6, 7, 0, 6, 2, 2, 2, 7, 5, 7, 8, 7, 0, 2, 7, 0, 2, 8, 8, 8, 8, 8, 0, 2, 0, 8, 1, 5, 9, 9, 8, 9, 1, 2, 2, 1, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3469_valid : lpqSparseCertificateCheck lpqOrder10Cert3469 = true := by
  decide +kernel

theorem lpqOrder10Cert3469_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3469 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3469_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3469.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3469 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3469 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3469 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3469 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3469 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3469 lpqOrder10Cert3469_semantic_valid) s

theorem lpqOrder10Cert3469_real_primal_bound (x : Fin lpqOrder10Cert3469.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3469 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3469 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3469 lpqOrder10Cert3469_valid x h

def lpqOrder10Cert3470 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10117,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 4, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 0, 6, 6, 2, 9, 7, 9, 2, 0, 0, 2, 7, 8, 9, 3, 7, 8, 0, 3, 3, 3, 7, 6, 6, 7, 4, 8, 0, 4, 0, 0, 8, 8, 9, 8, 7, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3470_valid : lpqSparseCertificateCheck lpqOrder10Cert3470 = true := by
  decide +kernel

theorem lpqOrder10Cert3470_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3470 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3470_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3470.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3470 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3470 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3470 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3470 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3470 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3470 lpqOrder10Cert3470_semantic_valid) s

theorem lpqOrder10Cert3470_real_primal_bound (x : Fin lpqOrder10Cert3470.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3470 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3470 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3470 lpqOrder10Cert3470_valid x h

def lpqOrder10Cert3471 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10118,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 0, 5, 1, 8, 9, 8, 1, 2, 0, 1, 0, 7, 8, 2, 6, 7, 0, 2, 2, 2, 2, 9, 8, 6, 3, 9, 0, 3, 2, 2, 3, 7, 8, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 2, 2, 7, 5, 7, 9, 7, 0, 2, 7, 0, 0, 8, 8, 8, 9, 8, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3471_valid : lpqSparseCertificateCheck lpqOrder10Cert3471 = true := by
  decide +kernel

theorem lpqOrder10Cert3471_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3471 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3471_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3471.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3471 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3471 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3471 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3471 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3471 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3471 lpqOrder10Cert3471_semantic_valid) s

theorem lpqOrder10Cert3471_real_primal_bound (x : Fin lpqOrder10Cert3471.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3471 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3471 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3471 lpqOrder10Cert3471_valid x h

def lpqOrder10Cert3472 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10119,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 0, 5, 1, 8, 9, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 2, 9, 9, 6, 3, 9, 0, 3, 2, 2, 3, 7, 8, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 2, 2, 7, 5, 7, 9, 7, 0, 2, 7, 0, 0, 8, 8, 8, 9, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3472_valid : lpqSparseCertificateCheck lpqOrder10Cert3472 = true := by
  decide +kernel

theorem lpqOrder10Cert3472_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3472 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3472_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3472.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3472 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3472 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3472 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3472 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3472 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3472 lpqOrder10Cert3472_semantic_valid) s

theorem lpqOrder10Cert3472_real_primal_bound (x : Fin lpqOrder10Cert3472.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3472 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3472 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3472 lpqOrder10Cert3472_valid x h

def lpqOrder10Cert3473 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10120,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 1, 5, 1, 8, 9, 9, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 3, 7, 9, 6, 3, 9, 1, 3, 2, 2, 3, 7, 9, 7, 9, 4, 0, 2, 4, 0, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 1, 7, 8, 6, 6, 7, 0, 6, 2, 2, 3, 7, 5, 7, 6, 7, 0, 2, 7, 0, 4, 8, 8, 8, 9, 7, 0, 2, 0, 8, 1, 5, 9, 8, 9, 9, 1, 3, 4, 1, 9],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3473_valid : lpqSparseCertificateCheck lpqOrder10Cert3473 = true := by
  decide +kernel

theorem lpqOrder10Cert3473_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3473 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3473_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3473.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3473 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3473 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3473 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3473 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3473 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3473 lpqOrder10Cert3473_semantic_valid) s

theorem lpqOrder10Cert3473_real_primal_bound (x : Fin lpqOrder10Cert3473.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3473 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3473 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3473 lpqOrder10Cert3473_valid x h

def lpqOrder10Cert3474 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10121,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 1, 5, 1, 8, 8, 9, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 3, 8, 8, 6, 3, 9, 0, 3, 2, 3, 3, 7, 9, 7, 9, 4, 0, 2, 4, 0, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 1, 7, 8, 6, 6, 7, 0, 6, 2, 2, 3, 7, 5, 7, 8, 7, 0, 2, 7, 0, 4, 8, 8, 8, 8, 7, 0, 2, 0, 8, 1, 5, 9, 8, 9, 9, 1, 3, 4, 1, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3474_valid : lpqSparseCertificateCheck lpqOrder10Cert3474 = true := by
  decide +kernel

theorem lpqOrder10Cert3474_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3474 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3474_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3474.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3474 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3474 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3474 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3474 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3474 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3474 lpqOrder10Cert3474_semantic_valid) s

theorem lpqOrder10Cert3474_real_primal_bound (x : Fin lpqOrder10Cert3474.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3474 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3474 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3474 lpqOrder10Cert3474_valid x h

def lpqOrder10Cert3475 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10122,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 1, 2, 1, 5, 1, 9, 7, 7, 1, 0, 1, 3, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 5, 7, 8, 3, 7, 1, 2, 3, 3, 3, 5, 7, 8, 7, 4, 1, 2, 4, 4, 1, 5, 5, 6, 7, 7, 5, 0, 1, 2, 1, 6, 5, 6, 8, 8, 0, 6, 1, 2, 2, 5, 7, 9, 7, 7, 1, 0, 7, 3, 1, 6, 9, 8, 8, 8, 0, 2, 3, 8, 2, 5, 9, 9, 9, 7, 1, 2, 1, 2, 9],
  demands := [(0, 3), (0, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3475_valid : lpqSparseCertificateCheck lpqOrder10Cert3475 = true := by
  decide +kernel

theorem lpqOrder10Cert3475_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3475 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3475_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3475.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3475 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3475 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3475 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3475 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3475 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3475 lpqOrder10Cert3475_semantic_valid) s

theorem lpqOrder10Cert3475_real_primal_bound (x : Fin lpqOrder10Cert3475.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3475 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3475 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3475 lpqOrder10Cert3475_valid x h

def lpqOrder10Cert3476 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10123,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 2, 0, 5, 1, 6, 7, 7, 1, 0, 1, 3, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 0, 9, 7, 8, 3, 7, 1, 2, 3, 3, 3, 9, 7, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 2, 0, 6, 5, 6, 9, 9, 0, 6, 1, 2, 0, 5, 7, 8, 7, 7, 1, 0, 7, 3, 3, 6, 7, 8, 8, 8, 0, 2, 3, 8, 3, 9, 5, 6, 9, 9, 0, 0, 3, 3, 9],
  demands := [(1, 2), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3476_valid : lpqSparseCertificateCheck lpqOrder10Cert3476 = true := by
  decide +kernel

theorem lpqOrder10Cert3476_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3476 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3476_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3476.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3476 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3476 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3476 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3476 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3476 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3476 lpqOrder10Cert3476_semantic_valid) s

theorem lpqOrder10Cert3476_real_primal_bound (x : Fin lpqOrder10Cert3476.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3476 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3476 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3476 lpqOrder10Cert3476_valid x h

def lpqOrder10Cert3477 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10124,
  edges := [(0, 5), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 1, 1, 5, 1, 9, 8, 8, 1, 3, 0, 1, 1, 7, 9, 2, 6, 7, 0, 2, 2, 3, 2, 7, 8, 6, 3, 8, 1, 3, 2, 3, 2, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 1, 1, 7, 9, 6, 6, 7, 0, 6, 2, 3, 2, 7, 5, 7, 6, 7, 0, 2, 7, 4, 2, 5, 8, 9, 8, 8, 1, 3, 4, 8, 1, 5, 9, 9, 8, 9, 1, 2, 2, 1, 9],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3477_valid : lpqSparseCertificateCheck lpqOrder10Cert3477 = true := by
  decide +kernel

theorem lpqOrder10Cert3477_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3477 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3477_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3477.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3477 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3477 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3477 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3477 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3477 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3477 lpqOrder10Cert3477_semantic_valid) s

theorem lpqOrder10Cert3477_real_primal_bound (x : Fin lpqOrder10Cert3477.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3477 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3477 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3477 lpqOrder10Cert3477_valid x h

def lpqOrder10Cert3478 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10125,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 1, 5, 1, 8, 9, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 3, 7, 9, 6, 3, 9, 1, 3, 2, 2, 3, 7, 8, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 1, 7, 8, 6, 6, 7, 0, 6, 2, 2, 3, 7, 5, 7, 6, 7, 0, 2, 7, 0, 4, 8, 8, 8, 9, 8, 0, 2, 0, 8, 1, 5, 9, 8, 9, 9, 1, 3, 4, 1, 9],
  demands := [(0, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3478_valid : lpqSparseCertificateCheck lpqOrder10Cert3478 = true := by
  decide +kernel

theorem lpqOrder10Cert3478_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3478 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3478_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3478.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3478 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3478 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3478 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3478 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3478 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3478 lpqOrder10Cert3478_semantic_valid) s

theorem lpqOrder10Cert3478_real_primal_bound (x : Fin lpqOrder10Cert3478.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3478 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3478 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3478 lpqOrder10Cert3478_valid x h

def lpqOrder10Cert3479 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10126,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 1, 0, 5, 1, 9, 8, 8, 1, 3, 0, 1, 1, 7, 9, 2, 6, 7, 0, 2, 2, 3, 2, 9, 8, 6, 3, 8, 1, 3, 2, 3, 3, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 1, 0, 7, 9, 6, 6, 7, 0, 6, 2, 3, 2, 7, 5, 7, 9, 7, 0, 2, 7, 4, 0, 5, 8, 9, 8, 8, 1, 3, 4, 8, 1, 9, 9, 9, 9, 9, 0, 2, 0, 1, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3479_valid : lpqSparseCertificateCheck lpqOrder10Cert3479 = true := by
  decide +kernel

theorem lpqOrder10Cert3479_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3479 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3479_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3479.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3479 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3479 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3479 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3479 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3479 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3479 lpqOrder10Cert3479_semantic_valid) s

theorem lpqOrder10Cert3479_real_primal_bound (x : Fin lpqOrder10Cert3479.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3479 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3479 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3479 lpqOrder10Cert3479_valid x h

def lpqOrder10Cert3480 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10131,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 0, 6, 6, 2, 7, 9, 9, 2, 0, 0, 2, 7, 8, 6, 3, 7, 8, 0, 3, 3, 0, 7, 6, 9, 7, 4, 9, 0, 4, 0, 4, 8, 8, 9, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 6, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (2, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3480_valid : lpqSparseCertificateCheck lpqOrder10Cert3480 = true := by
  decide +kernel

theorem lpqOrder10Cert3480_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3480 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3480_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3480.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3480 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3480 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3480 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3480 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3480 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3480 lpqOrder10Cert3480_semantic_valid) s

theorem lpqOrder10Cert3480_real_primal_bound (x : Fin lpqOrder10Cert3480.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3480 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3480 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3480 lpqOrder10Cert3480_valid x h

def lpqOrder10Cert3481 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10132,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 1, 5, 1, 9, 8, 8, 1, 3, 0, 1, 1, 7, 9, 2, 6, 7, 0, 2, 2, 3, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 1, 7, 9, 6, 6, 7, 0, 6, 2, 3, 2, 7, 5, 7, 8, 7, 0, 2, 7, 0, 2, 8, 8, 7, 8, 8, 0, 3, 0, 8, 1, 5, 9, 9, 9, 9, 1, 2, 2, 1, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3481_valid : lpqSparseCertificateCheck lpqOrder10Cert3481 = true := by
  decide +kernel

theorem lpqOrder10Cert3481_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3481 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3481_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3481.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3481 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3481 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3481 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3481 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3481 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3481 lpqOrder10Cert3481_semantic_valid) s

theorem lpqOrder10Cert3481_real_primal_bound (x : Fin lpqOrder10Cert3481.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3481 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3481 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3481 lpqOrder10Cert3481_valid x h

def lpqOrder10Cert3482 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10133,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 9, 8, 8, 1, 3, 0, 1, 1, 7, 9, 2, 6, 7, 0, 2, 2, 3, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 9, 6, 6, 7, 0, 6, 2, 3, 2, 7, 5, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 7, 8, 8, 0, 3, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3482_valid : lpqSparseCertificateCheck lpqOrder10Cert3482 = true := by
  decide +kernel

theorem lpqOrder10Cert3482_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3482 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3482_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3482.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3482 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3482 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3482 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3482 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3482 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3482 lpqOrder10Cert3482_semantic_valid) s

theorem lpqOrder10Cert3482_real_primal_bound (x : Fin lpqOrder10Cert3482.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3482 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3482 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3482 lpqOrder10Cert3482_valid x h

def lpqOrder10Cert3483 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10135,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 7, 0, 2, 2, 2, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 7, 8, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 7, 0, 6, 2, 2, 2, 7, 5, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3483_valid : lpqSparseCertificateCheck lpqOrder10Cert3483 = true := by
  decide +kernel

theorem lpqOrder10Cert3483_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3483 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3483_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3483.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3483 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3483 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3483 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3483 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3483 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3483 lpqOrder10Cert3483_semantic_valid) s

theorem lpqOrder10Cert3483_real_primal_bound (x : Fin lpqOrder10Cert3483.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3483 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3483 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3483 lpqOrder10Cert3483_valid x h

def lpqOrder10Cert3484 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10139,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 1, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 7, 0, 3, 1, 3, 1, 7, 7, 7, 8, 4, 0, 1, 4, 0, 4, 5, 7, 7, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 8, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 9, 9, 8, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3484_valid : lpqSparseCertificateCheck lpqOrder10Cert3484 = true := by
  decide +kernel

theorem lpqOrder10Cert3484_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3484 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3484_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3484.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3484 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3484 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3484 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3484 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3484 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3484 lpqOrder10Cert3484_semantic_valid) s

theorem lpqOrder10Cert3484_real_primal_bound (x : Fin lpqOrder10Cert3484.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3484 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3484 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3484 lpqOrder10Cert3484_valid x h

def lpqOrder10Cert3485 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10140,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 7, 7, 8, 1, 2, 1, 1, 1, 7, 7, 2, 6, 8, 0, 2, 2, 2, 2, 7, 7, 6, 3, 8, 0, 3, 3, 3, 2, 8, 8, 8, 8, 4, 0, 2, 0, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 8, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 7, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3485_valid : lpqSparseCertificateCheck lpqOrder10Cert3485 = true := by
  decide +kernel

theorem lpqOrder10Cert3485_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3485 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3485_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3485.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3485 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3485 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3485 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3485 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3485 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3485 lpqOrder10Cert3485_semantic_valid) s

theorem lpqOrder10Cert3485_real_primal_bound (x : Fin lpqOrder10Cert3485.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3485 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3485 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3485 lpqOrder10Cert3485_valid x h

def lpqOrder10Cert3486 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10141,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 1, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 7, 8, 7, 1, 2, 1, 1, 1, 7, 7, 2, 6, 7, 0, 2, 2, 2, 2, 8, 8, 6, 3, 7, 0, 3, 2, 3, 2, 7, 7, 7, 8, 4, 0, 2, 4, 0, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 2, 7, 7, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 7, 0, 2, 0, 8, 0, 9, 9, 9, 8, 9, 0, 2, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3486_valid : lpqSparseCertificateCheck lpqOrder10Cert3486 = true := by
  decide +kernel

theorem lpqOrder10Cert3486_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3486 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3486_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3486.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3486 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3486 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3486 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3486 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3486 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3486 lpqOrder10Cert3486_semantic_valid) s

theorem lpqOrder10Cert3486_real_primal_bound (x : Fin lpqOrder10Cert3486.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3486 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3486 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3486 lpqOrder10Cert3486_valid x h

def lpqOrder10Cert3487 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10142,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 0, 5, 1, 7, 9, 7, 1, 2, 1, 1, 1, 7, 7, 2, 6, 7, 0, 2, 2, 2, 2, 9, 9, 6, 3, 9, 0, 3, 2, 2, 3, 7, 7, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 2, 7, 7, 7, 9, 7, 0, 2, 7, 0, 0, 8, 8, 8, 9, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3487_valid : lpqSparseCertificateCheck lpqOrder10Cert3487 = true := by
  decide +kernel

theorem lpqOrder10Cert3487_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3487 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3487_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3487.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3487 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3487 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3487 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3487 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3487 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3487 lpqOrder10Cert3487_semantic_valid) s

theorem lpqOrder10Cert3487_real_primal_bound (x : Fin lpqOrder10Cert3487.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3487 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3487 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3487 lpqOrder10Cert3487_valid x h

def lpqOrder10Cert3488 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10143,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 7, 8, 7, 1, 2, 1, 1, 1, 7, 7, 2, 6, 7, 0, 2, 2, 3, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 7, 7, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 3, 2, 7, 7, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 7, 8, 8, 0, 3, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3488_valid : lpqSparseCertificateCheck lpqOrder10Cert3488 = true := by
  decide +kernel

theorem lpqOrder10Cert3488_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3488 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3488_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3488.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3488 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3488 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3488 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3488 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3488 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3488 lpqOrder10Cert3488_semantic_valid) s

theorem lpqOrder10Cert3488_real_primal_bound (x : Fin lpqOrder10Cert3488.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3488 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3488 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3488 lpqOrder10Cert3488_valid x h

def lpqOrder10Cert3489 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10144,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 7, 9, 7, 1, 2, 1, 0, 1, 7, 7, 2, 6, 7, 0, 2, 2, 2, 2, 8, 9, 6, 3, 8, 0, 3, 2, 3, 3, 7, 7, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 2, 7, 7, 7, 8, 7, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3489_valid : lpqSparseCertificateCheck lpqOrder10Cert3489 = true := by
  decide +kernel

theorem lpqOrder10Cert3489_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3489 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3489_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3489.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3489 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3489 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3489 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3489 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3489 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3489 lpqOrder10Cert3489_semantic_valid) s

theorem lpqOrder10Cert3489_real_primal_bound (x : Fin lpqOrder10Cert3489.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3489 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3489 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3489 lpqOrder10Cert3489_valid x h

def lpqOrder10Cert3490 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10145,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 7, 8, 7, 1, 2, 1, 1, 1, 7, 7, 2, 6, 7, 0, 2, 2, 2, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 7, 7, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 2, 7, 7, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3490_valid : lpqSparseCertificateCheck lpqOrder10Cert3490 = true := by
  decide +kernel

theorem lpqOrder10Cert3490_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3490 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3490_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3490.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3490 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3490 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3490 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3490 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3490 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3490 lpqOrder10Cert3490_semantic_valid) s

theorem lpqOrder10Cert3490_real_primal_bound (x : Fin lpqOrder10Cert3490.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3490 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3490 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3490 lpqOrder10Cert3490_valid x h

def lpqOrder10Cert3491 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10146,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 2, 0, 0, 0, 5, 1, 7, 7, 7, 1, 2, 1, 1, 1, 7, 7, 2, 6, 7, 0, 2, 2, 2, 2, 7, 7, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 2, 4, 4, 4, 5, 5, 7, 7, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 2, 7, 7, 7, 7, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3491_valid : lpqSparseCertificateCheck lpqOrder10Cert3491 = true := by
  decide +kernel

theorem lpqOrder10Cert3491_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3491 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3491_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3491.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3491 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3491 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3491 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3491 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3491 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3491 lpqOrder10Cert3491_semantic_valid) s

theorem lpqOrder10Cert3491_real_primal_bound (x : Fin lpqOrder10Cert3491.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3491 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3491 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3491 lpqOrder10Cert3491_valid x h

def lpqOrder10Cert3492 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10165,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 2, 5, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 5, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 3, 4, 0, 0, 8, 1, 6, 6, 7, 0, 1, 1, 3, 3, 8, 6, 2, 6, 7, 0, 2, 2, 3, 3, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 6, 6, 8, 8, 5, 3, 4, 0, 0, 8, 6, 6, 6, 7, 0, 6, 1, 3, 3, 8, 7, 7, 6, 7, 0, 1, 7, 4, 4, 8, 6, 6, 8, 8, 0, 3, 4, 8, 0, 9, 6, 6, 9, 9, 0, 3, 4, 0, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3492_valid : lpqSparseCertificateCheck lpqOrder10Cert3492 = true := by
  decide +kernel

theorem lpqOrder10Cert3492_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3492 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3492_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3492.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3492 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3492 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3492 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3492 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3492 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3492 lpqOrder10Cert3492_semantic_valid) s

theorem lpqOrder10Cert3492_real_primal_bound (x : Fin lpqOrder10Cert3492.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3492 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3492 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3492 lpqOrder10Cert3492_valid x h

def lpqOrder10Cert3493 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10166,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 1, 5, 1, 9, 9, 8, 1, 1, 2, 0, 1, 8, 9, 2, 7, 7, 0, 0, 2, 2, 2, 8, 9, 7, 3, 7, 0, 0, 3, 3, 3, 8, 9, 7, 7, 4, 0, 0, 4, 4, 2, 5, 5, 8, 8, 8, 5, 0, 2, 0, 1, 6, 6, 8, 8, 8, 0, 6, 2, 0, 1, 8, 9, 7, 7, 7, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 5, 9, 9, 9, 7, 1, 1, 2, 2, 9],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3493_valid : lpqSparseCertificateCheck lpqOrder10Cert3493 = true := by
  decide +kernel

theorem lpqOrder10Cert3493_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3493 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3493_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3493.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3493 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3493 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3493 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3493 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3493 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3493 lpqOrder10Cert3493_semantic_valid) s

theorem lpqOrder10Cert3493_real_primal_bound (x : Fin lpqOrder10Cert3493.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3493 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3493 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3493 lpqOrder10Cert3493_valid x h

def lpqOrder10Cert3494 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10167,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 4, 4, 1, 1, 5, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 5, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 8, 8, 8, 1, 1, 2, 0, 0, 8, 5, 2, 7, 7, 0, 0, 2, 2, 2, 8, 5, 7, 3, 7, 0, 0, 3, 3, 3, 8, 5, 7, 7, 4, 0, 0, 4, 4, 2, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 5, 7, 7, 7, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 5, 9, 9, 8, 0, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3494_valid : lpqSparseCertificateCheck lpqOrder10Cert3494 = true := by
  decide +kernel

theorem lpqOrder10Cert3494_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3494 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3494_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3494.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3494 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3494 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3494 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3494 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3494 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3494 lpqOrder10Cert3494_semantic_valid) s

theorem lpqOrder10Cert3494_real_primal_bound (x : Fin lpqOrder10Cert3494.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3494 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3494 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3494 lpqOrder10Cert3494_valid x h

def lpqOrder10Cert3495 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10168,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 1, 1, 6, 1, 6, 8, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 2, 2, 1, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 1, 1, 6, 6, 6, 8, 8, 0, 6, 0, 1, 1, 7, 7, 7, 8, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3495_valid : lpqSparseCertificateCheck lpqOrder10Cert3495 = true := by
  decide +kernel

theorem lpqOrder10Cert3495_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3495 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3495_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3495.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3495 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3495 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3495 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3495 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3495 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3495 lpqOrder10Cert3495_semantic_valid) s

theorem lpqOrder10Cert3495_real_primal_bound (x : Fin lpqOrder10Cert3495.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3495 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3495 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3495 lpqOrder10Cert3495_valid x h

def lpqOrder10Cert3496 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10169,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 9, 0, 0, 2, 0, 0, 5, 1, 8, 8, 9, 1, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 2, 9, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 5, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 5, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3496_valid : lpqSparseCertificateCheck lpqOrder10Cert3496 = true := by
  decide +kernel

theorem lpqOrder10Cert3496_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3496 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3496_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3496.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3496 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3496 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3496 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3496 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3496 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3496 lpqOrder10Cert3496_semantic_valid) s

theorem lpqOrder10Cert3496_real_primal_bound (x : Fin lpqOrder10Cert3496.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3496 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3496 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3496 lpqOrder10Cert3496_valid x h

def lpqOrder10Cert3497 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10170,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 8, 8, 8, 1, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 8, 7, 7, 4, 0, 0, 4, 4, 2, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 0, 9, 5, 9, 9, 8, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3497_valid : lpqSparseCertificateCheck lpqOrder10Cert3497 = true := by
  decide +kernel

theorem lpqOrder10Cert3497_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3497 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3497_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3497.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3497 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3497 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3497 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3497 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3497 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3497 lpqOrder10Cert3497_semantic_valid) s

theorem lpqOrder10Cert3497_real_primal_bound (x : Fin lpqOrder10Cert3497.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3497 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3497 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3497 lpqOrder10Cert3497_valid x h

def lpqOrder10Cert3498 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10171,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 2, 0, 0, 8, 8, 6, 3, 8, 9, 0, 0, 3, 3, 8, 8, 6, 8, 4, 9, 0, 0, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3498_valid : lpqSparseCertificateCheck lpqOrder10Cert3498 = true := by
  decide +kernel

theorem lpqOrder10Cert3498_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3498 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3498_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3498.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3498 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3498 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3498 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3498 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3498 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3498 lpqOrder10Cert3498_semantic_valid) s

theorem lpqOrder10Cert3498_real_primal_bound (x : Fin lpqOrder10Cert3498.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3498 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3498 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3498 lpqOrder10Cert3498_valid x h

def lpqOrder10Cert3499 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10190,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 0, 0, 6, 1, 6, 8, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 2, 2, 0, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 0, 0, 6, 6, 6, 8, 8, 0, 6, 0, 0, 0, 7, 7, 7, 8, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3499_valid : lpqSparseCertificateCheck lpqOrder10Cert3499 = true := by
  decide +kernel

theorem lpqOrder10Cert3499_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3499 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3499_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3499.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3499 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3499 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3499 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3499 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3499 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3499 lpqOrder10Cert3499_semantic_valid) s

theorem lpqOrder10Cert3499_real_primal_bound (x : Fin lpqOrder10Cert3499.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3499 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3499 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3499 lpqOrder10Cert3499_valid x h

def lpqOrder10Cert3500 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10195,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 2, 7, 6, 2, 9, 9, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3500_valid : lpqSparseCertificateCheck lpqOrder10Cert3500 = true := by
  decide +kernel

theorem lpqOrder10Cert3500_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3500 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3500_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3500.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3500 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3500 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3500 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3500 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3500 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3500 lpqOrder10Cert3500_semantic_valid) s

theorem lpqOrder10Cert3500_real_primal_bound (x : Fin lpqOrder10Cert3500.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3500 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3500 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3500 lpqOrder10Cert3500_valid x h

def lpqOrder10Cert3501 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10196,
  edges := [(0, 5), (0, 9), (1, 5), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (5, 7), (5, 8), (6, 9), (8, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 1, 2, 2, 2, 1, 2, 0, 3, 3, 3, 1, 2, 2, 2, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 2, 3, 3, 2, 0, 2, 2, 1, 1, 1, 2, 3, 3, 2, 2, 0, 2, 3, 3, 1, 2, 1, 1, 2, 2, 2, 0, 3, 1, 1, 2, 2, 2, 1, 1, 3, 3, 0, 2, 2, 1, 2, 2, 1, 1, 3, 1, 2, 0, 2, 3, 2, 2, 1, 1, 1, 1, 2, 2, 0, 1, 1, 1, 2, 2, 2, 2, 1, 3, 1, 0],
  parents := [0, 5, 7, 7, 8, 0, 9, 5, 5, 0, 5, 1, 7, 7, 8, 1, 9, 5, 5, 1, 9, 9, 2, 6, 8, 7, 2, 2, 2, 6, 9, 9, 6, 3, 8, 7, 3, 3, 3, 6, 5, 5, 8, 8, 4, 8, 2, 2, 4, 8, 5, 5, 7, 7, 8, 5, 9, 5, 5, 0, 9, 9, 6, 6, 8, 7, 6, 2, 2, 6, 5, 5, 7, 7, 8, 7, 2, 7, 2, 6, 5, 5, 8, 8, 8, 8, 2, 2, 8, 8, 9, 9, 6, 6, 8, 0, 9, 5, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3501_valid : lpqSparseCertificateCheck lpqOrder10Cert3501 = true := by
  decide +kernel

theorem lpqOrder10Cert3501_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3501 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3501_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3501.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3501 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3501 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3501 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3501 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3501 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3501 lpqOrder10Cert3501_semantic_valid) s

theorem lpqOrder10Cert3501_real_primal_bound (x : Fin lpqOrder10Cert3501.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3501 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3501 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3501 lpqOrder10Cert3501_valid x h

def lpqOrder10Cert3502 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10201,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 9, 0, 0, 0, 1, 0, 6, 1, 6, 8, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 2, 2, 0, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 9, 9, 5, 0, 0, 1, 0, 6, 6, 6, 9, 9, 0, 6, 0, 1, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3502_valid : lpqSparseCertificateCheck lpqOrder10Cert3502 = true := by
  decide +kernel

theorem lpqOrder10Cert3502_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3502 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3502_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3502.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3502 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3502 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3502 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3502 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3502 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3502 lpqOrder10Cert3502_semantic_valid) s

theorem lpqOrder10Cert3502_real_primal_bound (x : Fin lpqOrder10Cert3502.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3502 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3502 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3502 lpqOrder10Cert3502_valid x h

def lpqOrder10Cert3503 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10202,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 0, 1, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 1, 6, 7, 2, 8, 8, 0, 2, 2, 2, 0, 9, 8, 8, 3, 8, 1, 2, 1, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 9, 9, 5, 0, 0, 1, 0, 6, 5, 6, 9, 9, 0, 6, 0, 2, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3503_valid : lpqSparseCertificateCheck lpqOrder10Cert3503 = true := by
  decide +kernel

theorem lpqOrder10Cert3503_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3503 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3503_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3503.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3503 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3503 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3503 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3503 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3503 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3503 lpqOrder10Cert3503_semantic_valid) s

theorem lpqOrder10Cert3503_real_primal_bound (x : Fin lpqOrder10Cert3503.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3503 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3503 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3503 lpqOrder10Cert3503_valid x h

end Erdos23
