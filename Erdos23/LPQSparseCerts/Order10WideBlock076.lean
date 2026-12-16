module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3648 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10558,
  edges := [(0, 4), (0, 5), (0, 7), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 9), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 1, 1, 3, 1, 2, 3, 2, 0, 2, 2, 3, 1, 3, 1, 2, 1, 2, 2, 0, 2, 3, 3, 1, 1, 2, 1, 4, 2, 2, 0, 3, 3, 1, 3, 2, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 4, 1, 1, 3, 3, 2, 0, 2, 2, 1, 2, 3, 3, 1, 1, 2, 2, 0, 2, 1, 2, 1, 1, 1, 3, 2, 2, 2, 0, 3, 2, 2, 2, 2, 2, 1, 1, 1, 3, 0, 3, 3, 1, 1, 1, 4, 2, 2, 2, 3, 0],
  parents := [0, 5, 7, 6, 0, 0, 8, 0, 4, 1, 5, 1, 7, 9, 0, 1, 8, 1, 5, 1, 7, 7, 2, 6, 8, 8, 2, 2, 6, 2, 7, 9, 6, 3, 8, 8, 3, 2, 6, 3, 4, 5, 7, 6, 4, 0, 8, 0, 4, 1, 5, 5, 7, 9, 0, 5, 8, 0, 5, 1, 7, 7, 6, 6, 8, 8, 6, 2, 6, 2, 7, 7, 7, 9, 0, 0, 2, 7, 4, 1, 4, 5, 6, 6, 8, 8, 8, 0, 8, 1, 5, 9, 9, 9, 0, 1, 2, 1, 5, 9],
  demands := [(0, 3), (4, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3648_valid : lpqSparseCertificateCheck lpqOrder10Cert3648 = true := by
  decide +kernel

theorem lpqOrder10Cert3648_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3648 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3648_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3648.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3648 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3648 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3648 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3648 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3648 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3648 lpqOrder10Cert3648_semantic_valid) s

theorem lpqOrder10Cert3648_real_primal_bound (x : Fin lpqOrder10Cert3648.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3648 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3648 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3648 lpqOrder10Cert3648_valid x h

def lpqOrder10Cert3649 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10559,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 1, 0, 2, 5, 1, 7, 8, 7, 1, 0, 1, 1, 2, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 9, 0, 3, 2, 3, 3, 5, 7, 7, 9, 4, 1, 2, 4, 1, 4, 5, 5, 6, 6, 7, 5, 0, 1, 0, 2, 6, 5, 6, 6, 7, 0, 6, 2, 0, 2, 5, 7, 7, 8, 7, 1, 2, 7, 1, 2, 8, 8, 8, 8, 7, 0, 0, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3649_valid : lpqSparseCertificateCheck lpqOrder10Cert3649 = true := by
  decide +kernel

theorem lpqOrder10Cert3649_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3649 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3649_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3649.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3649 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3649 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3649 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3649 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3649 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3649 lpqOrder10Cert3649_semantic_valid) s

theorem lpqOrder10Cert3649_real_primal_bound (x : Fin lpqOrder10Cert3649.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3649 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3649 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3649 lpqOrder10Cert3649_valid x h

def lpqOrder10Cert3650 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10560,
  edges := [(0, 4), (0, 7), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 1, 3, 3, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 2, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 3, 3, 0],
  parents := [0, 5, 7, 7, 0, 9, 9, 0, 2, 4, 7, 1, 5, 6, 9, 1, 1, 2, 1, 5, 7, 5, 2, 7, 9, 2, 1, 2, 2, 5, 7, 6, 7, 3, 9, 1, 3, 3, 3, 6, 4, 5, 7, 7, 4, 9, 9, 0, 2, 4, 7, 5, 5, 6, 9, 5, 1, 2, 1, 5, 7, 6, 5, 6, 9, 1, 6, 3, 1, 6, 7, 5, 7, 7, 0, 2, 3, 7, 2, 4, 7, 8, 8, 8, 9, 1, 1, 2, 8, 5, 4, 5, 5, 6, 9, 9, 9, 0, 1, 9],
  demands := [(0, 1), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3650_valid : lpqSparseCertificateCheck lpqOrder10Cert3650 = true := by
  decide +kernel

theorem lpqOrder10Cert3650_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3650 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3650_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3650.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3650 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3650 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3650 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3650 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3650 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3650 lpqOrder10Cert3650_semantic_valid) s

theorem lpqOrder10Cert3650_real_primal_bound (x : Fin lpqOrder10Cert3650.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3650 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3650 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3650 lpqOrder10Cert3650_valid x h

def lpqOrder10Cert3651 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10561,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 2, 5, 1, 7, 8, 7, 1, 0, 1, 1, 2, 6, 7, 2, 6, 7, 0, 2, 2, 0, 2, 6, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 2, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 8, 7, 1, 2, 7, 1, 2, 8, 8, 6, 8, 8, 0, 0, 1, 8, 3, 6, 7, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3651_valid : lpqSparseCertificateCheck lpqOrder10Cert3651 = true := by
  decide +kernel

theorem lpqOrder10Cert3651_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3651 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3651_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3651.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3651 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3651 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3651 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3651 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3651 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3651 lpqOrder10Cert3651_semantic_valid) s

theorem lpqOrder10Cert3651_real_primal_bound (x : Fin lpqOrder10Cert3651.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3651 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3651 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3651 lpqOrder10Cert3651_valid x h

def lpqOrder10Cert3652 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10562,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 4, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 2, 5, 1, 7, 6, 7, 1, 0, 1, 0, 2, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 5, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 2, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 6, 7, 1, 2, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(1, 3), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3652_valid : lpqSparseCertificateCheck lpqOrder10Cert3652 = true := by
  decide +kernel

theorem lpqOrder10Cert3652_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3652 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3652_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3652.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3652 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3652 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3652 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3652 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3652 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3652 lpqOrder10Cert3652_semantic_valid) s

theorem lpqOrder10Cert3652_real_primal_bound (x : Fin lpqOrder10Cert3652.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3652 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3652 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3652 lpqOrder10Cert3652_valid x h

def lpqOrder10Cert3653 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10563,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 2, 5, 1, 7, 8, 7, 1, 0, 1, 1, 2, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 2, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 8, 7, 1, 2, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3653_valid : lpqSparseCertificateCheck lpqOrder10Cert3653 = true := by
  decide +kernel

theorem lpqOrder10Cert3653_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3653 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3653_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3653.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3653 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3653 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3653 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3653 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3653 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3653 lpqOrder10Cert3653_semantic_valid) s

theorem lpqOrder10Cert3653_real_primal_bound (x : Fin lpqOrder10Cert3653.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3653 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3653 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3653 lpqOrder10Cert3653_valid x h

def lpqOrder10Cert3654 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10564,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 3, 3, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 0, 0, 6, 6, 2, 8, 7, 8, 2, 0, 2, 0, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 6, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3654_valid : lpqSparseCertificateCheck lpqOrder10Cert3654 = true := by
  decide +kernel

theorem lpqOrder10Cert3654_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3654 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3654_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3654.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3654 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3654 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3654 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3654 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3654 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3654 lpqOrder10Cert3654_semantic_valid) s

theorem lpqOrder10Cert3654_real_primal_bound (x : Fin lpqOrder10Cert3654.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3654 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3654 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3654 lpqOrder10Cert3654_valid x h

def lpqOrder10Cert3655 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10565,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 8, 7, 8, 1, 2, 0, 1, 0, 7, 8, 2, 6, 6, 0, 2, 2, 2, 2, 7, 8, 6, 3, 6, 0, 3, 3, 2, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 8, 6, 6, 6, 0, 6, 2, 2, 2, 7, 5, 7, 7, 8, 0, 2, 7, 0, 0, 8, 8, 8, 7, 8, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3655_valid : lpqSparseCertificateCheck lpqOrder10Cert3655 = true := by
  decide +kernel

theorem lpqOrder10Cert3655_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3655 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3655_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3655.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3655 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3655 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3655 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3655 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3655 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3655 lpqOrder10Cert3655_semantic_valid) s

theorem lpqOrder10Cert3655_real_primal_bound (x : Fin lpqOrder10Cert3655.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3655 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3655 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3655 lpqOrder10Cert3655_valid x h

def lpqOrder10Cert3656 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10566,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 2, 5, 1, 7, 8, 7, 1, 0, 1, 1, 2, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 2, 6, 5, 6, 6, 7, 0, 6, 0, 0, 2, 7, 7, 7, 6, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3656_valid : lpqSparseCertificateCheck lpqOrder10Cert3656 = true := by
  decide +kernel

theorem lpqOrder10Cert3656_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3656 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3656_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3656.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3656 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3656 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3656 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3656 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3656 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3656 lpqOrder10Cert3656_semantic_valid) s

theorem lpqOrder10Cert3656_real_primal_bound (x : Fin lpqOrder10Cert3656.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3656 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3656 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3656 lpqOrder10Cert3656_valid x h

def lpqOrder10Cert3657 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10567,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 9, 7, 0, 2, 0, 0, 0, 5, 1, 7, 9, 7, 1, 2, 1, 1, 0, 7, 7, 2, 6, 7, 0, 2, 2, 2, 2, 9, 7, 6, 3, 9, 0, 3, 2, 2, 3, 7, 7, 7, 9, 4, 0, 2, 4, 4, 4, 5, 5, 7, 9, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 2, 2, 7, 7, 7, 9, 7, 0, 2, 7, 0, 0, 8, 8, 8, 9, 8, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 3), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3657_valid : lpqSparseCertificateCheck lpqOrder10Cert3657 = true := by
  decide +kernel

theorem lpqOrder10Cert3657_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3657 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3657_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3657.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3657 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3657 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3657 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3657 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3657 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3657 lpqOrder10Cert3657_semantic_valid) s

theorem lpqOrder10Cert3657_real_primal_bound (x : Fin lpqOrder10Cert3657.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3657 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3657 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3657 lpqOrder10Cert3657_valid x h

def lpqOrder10Cert3658 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10568,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 6, 8, 0, 1, 1, 0, 1, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 7, 0, 3, 3, 1, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 8, 8, 6, 8, 5, 1, 1, 0, 1, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 6, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3658_valid : lpqSparseCertificateCheck lpqOrder10Cert3658 = true := by
  decide +kernel

theorem lpqOrder10Cert3658_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3658 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3658_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3658.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3658 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3658 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3658 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3658 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3658 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3658 lpqOrder10Cert3658_semantic_valid) s

theorem lpqOrder10Cert3658_real_primal_bound (x : Fin lpqOrder10Cert3658.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3658 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3658 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3658 lpqOrder10Cert3658_valid x h

def lpqOrder10Cert3659 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10569,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 2, 5, 1, 8, 8, 8, 1, 0, 0, 1, 2, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 2, 6, 5, 6, 6, 7, 0, 6, 0, 0, 2, 7, 5, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 8, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3659_valid : lpqSparseCertificateCheck lpqOrder10Cert3659 = true := by
  decide +kernel

theorem lpqOrder10Cert3659_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3659 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3659_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3659.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3659 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3659 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3659 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3659 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3659 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3659 lpqOrder10Cert3659_semantic_valid) s

theorem lpqOrder10Cert3659_real_primal_bound (x : Fin lpqOrder10Cert3659.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3659 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3659 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3659 lpqOrder10Cert3659_valid x h

def lpqOrder10Cert3660 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10570,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 1, 2, 5, 1, 7, 7, 8, 1, 0, 1, 1, 2, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 1, 2, 6, 5, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 7, 7, 8, 0, 0, 7, 1, 2, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3660_valid : lpqSparseCertificateCheck lpqOrder10Cert3660 = true := by
  decide +kernel

theorem lpqOrder10Cert3660_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3660 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3660_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3660.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3660 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3660 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3660 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3660 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3660 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3660 lpqOrder10Cert3660_semantic_valid) s

theorem lpqOrder10Cert3660_real_primal_bound (x : Fin lpqOrder10Cert3660.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3660 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3660 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3660 lpqOrder10Cert3660_valid x h

def lpqOrder10Cert3661 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10571,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 6, 7, 1, 0, 1, 0, 0, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 5, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 6, 7, 1, 2, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3661_valid : lpqSparseCertificateCheck lpqOrder10Cert3661 = true := by
  decide +kernel

theorem lpqOrder10Cert3661_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3661 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3661_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3661.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3661 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3661 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3661 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3661 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3661 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3661 lpqOrder10Cert3661_semantic_valid) s

theorem lpqOrder10Cert3661_real_primal_bound (x : Fin lpqOrder10Cert3661.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3661 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3661 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3661 lpqOrder10Cert3661_valid x h

def lpqOrder10Cert3662 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10572,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 1, 1, 2, 5, 1, 7, 7, 7, 1, 0, 1, 1, 2, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 7, 6, 3, 7, 0, 3, 3, 3, 3, 5, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 1, 1, 2, 6, 5, 6, 6, 7, 0, 6, 2, 2, 2, 5, 7, 7, 7, 7, 1, 2, 7, 1, 2, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3662_valid : lpqSparseCertificateCheck lpqOrder10Cert3662 = true := by
  decide +kernel

theorem lpqOrder10Cert3662_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3662 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3662_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3662.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3662 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3662 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3662 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3662 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3662 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3662 lpqOrder10Cert3662_semantic_valid) s

theorem lpqOrder10Cert3662_real_primal_bound (x : Fin lpqOrder10Cert3662.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3662 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3662 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3662 lpqOrder10Cert3662_valid x h

def lpqOrder10Cert3663 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10573,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 2, 5, 1, 7, 7, 7, 1, 0, 1, 1, 2, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 7, 6, 3, 7, 0, 3, 3, 3, 3, 8, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 2, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 7, 1, 2, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3663_valid : lpqSparseCertificateCheck lpqOrder10Cert3663 = true := by
  decide +kernel

theorem lpqOrder10Cert3663_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3663 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3663_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3663.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3663 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3663 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3663 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3663 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3663 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3663 lpqOrder10Cert3663_semantic_valid) s

theorem lpqOrder10Cert3663_real_primal_bound (x : Fin lpqOrder10Cert3663.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3663 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3663 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3663 lpqOrder10Cert3663_valid x h

def lpqOrder10Cert3664 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10575,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 2, 5, 1, 7, 7, 7, 1, 0, 1, 1, 2, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 7, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 2, 6, 5, 6, 6, 7, 0, 6, 0, 0, 2, 7, 7, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3664_valid : lpqSparseCertificateCheck lpqOrder10Cert3664 = true := by
  decide +kernel

theorem lpqOrder10Cert3664_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3664 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3664_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3664.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3664 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3664 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3664 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3664 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3664 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3664 lpqOrder10Cert3664_semantic_valid) s

theorem lpqOrder10Cert3664_real_primal_bound (x : Fin lpqOrder10Cert3664.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3664 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3664 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3664 lpqOrder10Cert3664_valid x h

def lpqOrder10Cert3665 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10580,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 5, 1, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 6, 0, 1, 0, 0, 1, 7, 1, 6, 6, 6, 0, 1, 1, 1, 1, 7, 6, 2, 6, 6, 0, 2, 2, 2, 2, 7, 6, 6, 3, 6, 0, 3, 3, 3, 3, 7, 6, 6, 6, 4, 0, 4, 1, 1, 4, 5, 7, 7, 7, 6, 5, 1, 0, 0, 1, 7, 6, 6, 6, 6, 0, 6, 1, 1, 1, 7, 7, 7, 7, 6, 0, 1, 7, 0, 1, 8, 8, 8, 8, 6, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3665_valid : lpqSparseCertificateCheck lpqOrder10Cert3665 = true := by
  decide +kernel

theorem lpqOrder10Cert3665_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3665 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3665_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3665.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3665 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3665 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3665 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3665 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3665 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3665 lpqOrder10Cert3665_semantic_valid) s

theorem lpqOrder10Cert3665_real_primal_bound (x : Fin lpqOrder10Cert3665.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3665 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3665 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3665 lpqOrder10Cert3665_valid x h

def lpqOrder10Cert3666 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10581,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 1, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 1, 1, 6, 5, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 7, 7, 8, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3666_valid : lpqSparseCertificateCheck lpqOrder10Cert3666 = true := by
  decide +kernel

theorem lpqOrder10Cert3666_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3666 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3666_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3666.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3666 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3666 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3666 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3666 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3666 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3666 lpqOrder10Cert3666_semantic_valid) s

theorem lpqOrder10Cert3666_real_primal_bound (x : Fin lpqOrder10Cert3666.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3666 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3666 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3666 lpqOrder10Cert3666_valid x h

def lpqOrder10Cert3667 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10582,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 2, 5, 1, 6, 6, 8, 1, 1, 1, 1, 2, 6, 6, 2, 6, 8, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 2, 6, 6, 6, 6, 8, 0, 6, 0, 0, 2, 7, 7, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3667_valid : lpqSparseCertificateCheck lpqOrder10Cert3667 = true := by
  decide +kernel

theorem lpqOrder10Cert3667_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3667 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3667_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3667.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3667 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3667 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3667 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3667 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3667 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3667 lpqOrder10Cert3667_semantic_valid) s

theorem lpqOrder10Cert3667_real_primal_bound (x : Fin lpqOrder10Cert3667.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3667 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3667 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3667 lpqOrder10Cert3667_valid x h

def lpqOrder10Cert3668 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10583,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 2, 5, 1, 6, 6, 7, 1, 1, 1, 1, 2, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 2, 6, 6, 6, 6, 7, 0, 6, 0, 0, 2, 7, 7, 7, 6, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3668_valid : lpqSparseCertificateCheck lpqOrder10Cert3668 = true := by
  decide +kernel

theorem lpqOrder10Cert3668_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3668 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3668_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3668.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3668 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3668 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3668 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3668 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3668 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3668 lpqOrder10Cert3668_semantic_valid) s

theorem lpqOrder10Cert3668_real_primal_bound (x : Fin lpqOrder10Cert3668.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3668 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3668 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3668 lpqOrder10Cert3668_valid x h

def lpqOrder10Cert3669 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10584,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 4, 2, 2, 0, 3, 1, 3, 3, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 9, 0, 2, 0, 0, 0, 5, 1, 7, 7, 9, 1, 2, 1, 1, 0, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 3, 3, 9, 7, 6, 6, 4, 0, 4, 2, 2, 4, 5, 5, 7, 7, 9, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 9, 0, 2, 7, 0, 0, 8, 8, 8, 8, 9, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3669_valid : lpqSparseCertificateCheck lpqOrder10Cert3669 = true := by
  decide +kernel

theorem lpqOrder10Cert3669_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3669 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3669_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3669.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3669 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3669 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3669 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3669 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3669 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3669 lpqOrder10Cert3669_semantic_valid) s

theorem lpqOrder10Cert3669_real_primal_bound (x : Fin lpqOrder10Cert3669.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3669 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3669 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3669 lpqOrder10Cert3669_valid x h

def lpqOrder10Cert3670 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10585,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 7, 7, 8, 1, 2, 1, 0, 0, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 3, 3, 8, 7, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3670_valid : lpqSparseCertificateCheck lpqOrder10Cert3670 = true := by
  decide +kernel

theorem lpqOrder10Cert3670_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3670 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3670_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3670.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3670 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3670 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3670 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3670 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3670 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3670 lpqOrder10Cert3670_semantic_valid) s

theorem lpqOrder10Cert3670_real_primal_bound (x : Fin lpqOrder10Cert3670.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3670 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3670 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3670 lpqOrder10Cert3670_valid x h

def lpqOrder10Cert3671 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10586,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 7, 7, 9, 1, 2, 1, 0, 1, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 3, 3, 8, 9, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3671_valid : lpqSparseCertificateCheck lpqOrder10Cert3671 = true := by
  decide +kernel

theorem lpqOrder10Cert3671_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3671 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3671_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3671.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3671 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3671 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3671 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3671 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3671 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3671 lpqOrder10Cert3671_semantic_valid) s

theorem lpqOrder10Cert3671_real_primal_bound (x : Fin lpqOrder10Cert3671.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3671 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3671 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3671 lpqOrder10Cert3671_valid x h

def lpqOrder10Cert3672 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10587,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 2, 5, 1, 6, 6, 7, 1, 1, 1, 1, 2, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 2, 6, 6, 6, 6, 7, 0, 6, 0, 0, 2, 7, 7, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3672_valid : lpqSparseCertificateCheck lpqOrder10Cert3672 = true := by
  decide +kernel

theorem lpqOrder10Cert3672_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3672 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3672_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3672.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3672 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3672 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3672 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3672 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3672 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3672 lpqOrder10Cert3672_semantic_valid) s

theorem lpqOrder10Cert3672_real_primal_bound (x : Fin lpqOrder10Cert3672.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3672 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3672 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3672 lpqOrder10Cert3672_valid x h

def lpqOrder10Cert3673 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10588,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 4, 2, 2, 0, 5, 1, 3, 3, 1, 1, 1, 3, 3, 5, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 6, 0, 2, 0, 0, 2, 5, 1, 7, 8, 6, 1, 2, 1, 1, 2, 7, 7, 2, 6, 6, 0, 2, 2, 3, 2, 8, 8, 6, 3, 6, 0, 3, 2, 3, 3, 7, 7, 6, 6, 4, 0, 4, 2, 3, 4, 5, 5, 7, 8, 6, 5, 2, 0, 0, 2, 7, 7, 6, 6, 6, 0, 6, 2, 3, 2, 7, 7, 7, 8, 6, 0, 2, 7, 0, 2, 8, 8, 7, 8, 6, 0, 3, 0, 8, 3, 7, 7, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(302, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3673_valid : lpqSparseCertificateCheck lpqOrder10Cert3673 = true := by
  decide +kernel

theorem lpqOrder10Cert3673_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3673 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3673_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3673.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3673 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3673 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3673 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3673 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3673 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3673 lpqOrder10Cert3673_semantic_valid) s

theorem lpqOrder10Cert3673_real_primal_bound (x : Fin lpqOrder10Cert3673.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3673 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3673 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3673 lpqOrder10Cert3673_valid x h

def lpqOrder10Cert3674 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10589,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 4, 2, 2, 0, 5, 1, 3, 3, 1, 1, 1, 3, 3, 5, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 6, 0, 2, 0, 0, 2, 5, 1, 7, 8, 6, 1, 2, 1, 1, 2, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 8, 8, 6, 3, 6, 0, 3, 2, 3, 3, 7, 7, 6, 6, 4, 0, 4, 2, 2, 4, 5, 5, 7, 8, 6, 5, 2, 0, 0, 2, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 8, 6, 0, 2, 7, 0, 2, 8, 8, 8, 8, 6, 0, 2, 0, 8, 2, 7, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3674_valid : lpqSparseCertificateCheck lpqOrder10Cert3674 = true := by
  decide +kernel

theorem lpqOrder10Cert3674_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3674 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3674_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3674.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3674 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3674 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3674 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3674 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3674 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3674 lpqOrder10Cert3674_semantic_valid) s

theorem lpqOrder10Cert3674_real_primal_bound (x : Fin lpqOrder10Cert3674.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3674 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3674 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3674 lpqOrder10Cert3674_valid x h

def lpqOrder10Cert3675 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10590,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 4, 4, 2, 0, 3, 1, 3, 3, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 4, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 4, 3, 3, 3, 1, 1, 4, 2, 2, 4, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 1, 0, 3, 5, 1, 5, 7, 6, 1, 0, 1, 1, 3, 5, 5, 2, 7, 6, 2, 0, 2, 2, 3, 6, 7, 7, 3, 6, 0, 3, 3, 0, 3, 6, 5, 5, 6, 4, 0, 4, 3, 0, 4, 5, 5, 5, 6, 6, 5, 0, 1, 0, 3, 6, 5, 5, 6, 6, 0, 6, 3, 0, 3, 5, 7, 7, 7, 6, 1, 3, 7, 1, 3, 8, 8, 8, 6, 6, 0, 0, 1, 8, 3, 6, 7, 7, 9, 9, 0, 3, 3, 0, 9],
  demands := [(1, 4), (2, 4), (5, 9), (8, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(300, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3675_valid : lpqSparseCertificateCheck lpqOrder10Cert3675 = true := by
  decide +kernel

theorem lpqOrder10Cert3675_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3675 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3675_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3675.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3675 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3675 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3675 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3675 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3675 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3675 lpqOrder10Cert3675_semantic_valid) s

theorem lpqOrder10Cert3675_real_primal_bound (x : Fin lpqOrder10Cert3675.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3675 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3675 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3675 lpqOrder10Cert3675_valid x h

def lpqOrder10Cert3676 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10591,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 2, 5, 1, 7, 8, 8, 1, 2, 1, 1, 2, 7, 7, 2, 6, 6, 0, 2, 2, 3, 2, 8, 8, 6, 3, 6, 0, 3, 2, 3, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 2, 7, 7, 6, 6, 6, 0, 6, 2, 3, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 2, 8, 8, 7, 8, 8, 0, 3, 0, 8, 3, 7, 7, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3676_valid : lpqSparseCertificateCheck lpqOrder10Cert3676 = true := by
  decide +kernel

theorem lpqOrder10Cert3676_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3676 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3676_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3676.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3676 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3676 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3676 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3676 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3676 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3676 lpqOrder10Cert3676_semantic_valid) s

theorem lpqOrder10Cert3676_real_primal_bound (x : Fin lpqOrder10Cert3676.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3676 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3676 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3676 lpqOrder10Cert3676_valid x h

def lpqOrder10Cert3677 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10592,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 4, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 2, 5, 1, 7, 8, 8, 1, 2, 1, 0, 2, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 8, 7, 6, 3, 6, 0, 3, 2, 3, 3, 8, 7, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 2, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 2, 8, 5, 8, 8, 8, 0, 2, 0, 8, 2, 7, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3677_valid : lpqSparseCertificateCheck lpqOrder10Cert3677 = true := by
  decide +kernel

theorem lpqOrder10Cert3677_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3677 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3677_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3677.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3677 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3677 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3677 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3677 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3677 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3677 lpqOrder10Cert3677_semantic_valid) s

theorem lpqOrder10Cert3677_real_primal_bound (x : Fin lpqOrder10Cert3677.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3677 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3677 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3677 lpqOrder10Cert3677_valid x h

def lpqOrder10Cert3678 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10593,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 2, 5, 1, 7, 8, 8, 1, 2, 1, 1, 2, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 8, 8, 6, 3, 6, 0, 3, 2, 3, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 2, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 2, 8, 8, 8, 8, 8, 0, 2, 0, 8, 2, 7, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3678_valid : lpqSparseCertificateCheck lpqOrder10Cert3678 = true := by
  decide +kernel

theorem lpqOrder10Cert3678_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3678 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3678_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3678.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3678 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3678 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3678 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3678 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3678 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3678 lpqOrder10Cert3678_semantic_valid) s

theorem lpqOrder10Cert3678_real_primal_bound (x : Fin lpqOrder10Cert3678.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3678 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3678 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3678 lpqOrder10Cert3678_valid x h

def lpqOrder10Cert3679 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10598,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 2, 3, 1, 3, 1, 2, 4, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 8, 7, 7, 1, 0, 1, 0, 6, 6, 2, 8, 7, 7, 2, 0, 2, 0, 7, 8, 8, 3, 7, 7, 0, 3, 3, 3, 7, 6, 6, 7, 4, 7, 0, 4, 0, 4, 7, 6, 6, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 7, 7, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3679_valid : lpqSparseCertificateCheck lpqOrder10Cert3679 = true := by
  decide +kernel

theorem lpqOrder10Cert3679_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3679 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3679_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3679.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3679 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3679 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3679 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3679 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3679 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3679 lpqOrder10Cert3679_semantic_valid) s

theorem lpqOrder10Cert3679_real_primal_bound (x : Fin lpqOrder10Cert3679.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3679 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3679 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3679 lpqOrder10Cert3679_valid x h

def lpqOrder10Cert3680 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10599,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 4, 2, 1, 5, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 5, 1, 1, 3, 4, 0, 4, 2, 2, 1, 1, 3, 3, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 7, 1, 2, 1, 0, 0, 8, 5, 2, 6, 8, 0, 2, 0, 2, 2, 8, 5, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 8, 8, 4, 0, 2, 4, 4, 4, 5, 5, 8, 8, 7, 5, 2, 0, 0, 0, 8, 5, 6, 6, 8, 0, 6, 0, 2, 2, 7, 7, 8, 8, 7, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 2), (1, 3), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3680_valid : lpqSparseCertificateCheck lpqOrder10Cert3680 = true := by
  decide +kernel

theorem lpqOrder10Cert3680_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3680 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3680_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3680.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3680 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3680 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3680 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3680 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3680 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3680 lpqOrder10Cert3680_semantic_valid) s

theorem lpqOrder10Cert3680_real_primal_bound (x : Fin lpqOrder10Cert3680.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3680 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3680 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3680 lpqOrder10Cert3680_valid x h

def lpqOrder10Cert3681 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10600,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 5, 5, 0, 2, 4, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 1, 1, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 1, 6, 7, 7, 3, 7, 0, 1, 3, 3, 3, 6, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 1, 1, 1, 6, 6, 6, 7, 7, 0, 6, 1, 1, 1, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3681_valid : lpqSparseCertificateCheck lpqOrder10Cert3681 = true := by
  decide +kernel

theorem lpqOrder10Cert3681_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3681 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3681_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3681.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3681 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3681 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3681 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3681 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3681 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3681 lpqOrder10Cert3681_semantic_valid) s

theorem lpqOrder10Cert3681_real_primal_bound (x : Fin lpqOrder10Cert3681.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3681 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3681 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3681 lpqOrder10Cert3681_valid x h

def lpqOrder10Cert3682 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10601,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 1, 1, 1, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 5, 7, 8, 3, 7, 1, 2, 3, 3, 3, 5, 7, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 1, 1, 1, 6, 5, 6, 8, 8, 0, 6, 1, 2, 2, 5, 7, 8, 7, 7, 1, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 3), (0, 4), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3682_valid : lpqSparseCertificateCheck lpqOrder10Cert3682 = true := by
  decide +kernel

theorem lpqOrder10Cert3682_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3682 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3682_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3682.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3682 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3682 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3682 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3682 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3682 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3682 lpqOrder10Cert3682_semantic_valid) s

theorem lpqOrder10Cert3682_real_primal_bound (x : Fin lpqOrder10Cert3682.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3682 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3682 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3682 lpqOrder10Cert3682_valid x h

def lpqOrder10Cert3683 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10602,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 2, 5, 1, 8, 8, 8, 1, 2, 0, 1, 2, 7, 8, 2, 6, 6, 0, 2, 2, 2, 2, 7, 8, 6, 3, 6, 0, 3, 3, 3, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 2, 7, 8, 6, 6, 6, 0, 6, 2, 2, 2, 7, 5, 7, 7, 8, 0, 2, 7, 0, 2, 8, 8, 8, 8, 8, 0, 2, 0, 8, 2, 7, 8, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3683_valid : lpqSparseCertificateCheck lpqOrder10Cert3683 = true := by
  decide +kernel

theorem lpqOrder10Cert3683_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3683 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3683_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3683.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3683 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3683 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3683 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3683 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3683 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3683 lpqOrder10Cert3683_semantic_valid) s

theorem lpqOrder10Cert3683_real_primal_bound (x : Fin lpqOrder10Cert3683.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3683 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3683 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3683 lpqOrder10Cert3683_valid x h

def lpqOrder10Cert3684 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10606,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 8, 8, 7, 1, 0, 1, 0, 6, 6, 2, 7, 7, 7, 2, 0, 0, 0, 7, 8, 6, 3, 7, 7, 0, 3, 3, 3, 7, 8, 6, 7, 4, 7, 0, 4, 4, 4, 7, 6, 6, 7, 7, 5, 0, 5, 0, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 7, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3684_valid : lpqSparseCertificateCheck lpqOrder10Cert3684 = true := by
  decide +kernel

theorem lpqOrder10Cert3684_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3684 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3684_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3684.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3684 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3684 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3684 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3684 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3684 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3684 lpqOrder10Cert3684_semantic_valid) s

theorem lpqOrder10Cert3684_real_primal_bound (x : Fin lpqOrder10Cert3684.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3684 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3684 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3684 lpqOrder10Cert3684_valid x h

def lpqOrder10Cert3685 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10607,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 4, 2, 2, 0, 5, 1, 3, 3, 1, 1, 1, 3, 3, 5, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 6, 0, 2, 0, 0, 2, 5, 1, 7, 7, 6, 1, 2, 1, 1, 2, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 3, 3, 7, 7, 6, 6, 4, 0, 4, 2, 2, 4, 5, 5, 7, 7, 6, 5, 2, 0, 0, 2, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 6, 0, 2, 7, 0, 2, 8, 8, 8, 8, 6, 0, 2, 0, 8, 2, 7, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((100 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3685_valid : lpqSparseCertificateCheck lpqOrder10Cert3685 = true := by
  decide +kernel

theorem lpqOrder10Cert3685_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3685 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3685_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3685.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3685 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3685 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3685 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3685 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3685 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3685 lpqOrder10Cert3685_semantic_valid) s

theorem lpqOrder10Cert3685_real_primal_bound (x : Fin lpqOrder10Cert3685.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3685 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3685 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3685 lpqOrder10Cert3685_valid x h

def lpqOrder10Cert3686 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10608,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 4, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 0, 0, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 8, 7, 6, 3, 6, 0, 3, 2, 3, 3, 8, 7, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 3), (1, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3686_valid : lpqSparseCertificateCheck lpqOrder10Cert3686 = true := by
  decide +kernel

theorem lpqOrder10Cert3686_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3686 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3686_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3686.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3686 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3686 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3686 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3686 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3686 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3686 lpqOrder10Cert3686_semantic_valid) s

theorem lpqOrder10Cert3686_real_primal_bound (x : Fin lpqOrder10Cert3686.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3686 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3686 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3686 lpqOrder10Cert3686_valid x h

def lpqOrder10Cert3687 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10609,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 2, 5, 1, 7, 7, 8, 1, 2, 1, 1, 2, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 3, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 2, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 2, 8, 8, 8, 8, 8, 0, 2, 0, 8, 2, 7, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3687_valid : lpqSparseCertificateCheck lpqOrder10Cert3687 = true := by
  decide +kernel

theorem lpqOrder10Cert3687_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3687 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3687_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3687.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3687 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3687 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3687 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3687 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3687 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3687 lpqOrder10Cert3687_semantic_valid) s

theorem lpqOrder10Cert3687_real_primal_bound (x : Fin lpqOrder10Cert3687.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3687 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3687 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3687 lpqOrder10Cert3687_valid x h

def lpqOrder10Cert3688 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10612,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 4, 4, 1, 1, 5, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 5, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 8, 8, 8, 1, 1, 2, 0, 0, 8, 5, 2, 7, 7, 0, 0, 2, 2, 2, 8, 5, 7, 3, 7, 0, 0, 3, 3, 3, 8, 5, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 5, 7, 7, 7, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3688_valid : lpqSparseCertificateCheck lpqOrder10Cert3688 = true := by
  decide +kernel

theorem lpqOrder10Cert3688_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3688 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3688_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3688.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3688 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3688 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3688 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3688 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3688 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3688 lpqOrder10Cert3688_semantic_valid) s

theorem lpqOrder10Cert3688_real_primal_bound (x : Fin lpqOrder10Cert3688.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3688 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3688 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3688 lpqOrder10Cert3688_valid x h

def lpqOrder10Cert3689 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10613,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 1, 1, 1, 6, 1, 7, 7, 7, 0, 1, 1, 1, 1, 6, 7, 2, 7, 7, 0, 1, 2, 2, 2, 6, 7, 7, 3, 7, 0, 1, 3, 3, 3, 6, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 7, 7, 7, 5, 0, 1, 1, 1, 6, 6, 7, 7, 7, 0, 6, 1, 1, 1, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3689_valid : lpqSparseCertificateCheck lpqOrder10Cert3689 = true := by
  decide +kernel

theorem lpqOrder10Cert3689_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3689 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3689_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3689.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3689 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3689 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3689 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3689 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3689 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3689 lpqOrder10Cert3689_semantic_valid) s

theorem lpqOrder10Cert3689_real_primal_bound (x : Fin lpqOrder10Cert3689.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3689 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3689 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3689 lpqOrder10Cert3689_valid x h

def lpqOrder10Cert3690 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10614,
  edges := [(0, 5), (0, 9), (1, 5), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 4, 4, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 3, 3, 1, 1, 1, 4, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 9, 9, 0, 2, 2, 2, 0, 5, 1, 9, 9, 9, 1, 2, 2, 2, 1, 9, 9, 2, 6, 6, 0, 2, 2, 2, 2, 9, 9, 6, 3, 6, 0, 3, 3, 3, 3, 9, 9, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 9, 9, 9, 5, 2, 2, 2, 0, 9, 9, 6, 6, 6, 0, 6, 2, 2, 2, 9, 9, 7, 7, 7, 0, 2, 7, 2, 2, 9, 9, 8, 8, 8, 0, 2, 2, 8, 2, 9, 9, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3690_valid : lpqSparseCertificateCheck lpqOrder10Cert3690 = true := by
  decide +kernel

theorem lpqOrder10Cert3690_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3690 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3690_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3690.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3690 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3690 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3690 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3690 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3690 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3690 lpqOrder10Cert3690_semantic_valid) s

theorem lpqOrder10Cert3690_real_primal_bound (x : Fin lpqOrder10Cert3690.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3690 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3690 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3690 lpqOrder10Cert3690_valid x h

def lpqOrder10Cert3691 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10615,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 3, 3, 3, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 4, 4, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 7, 0, 0, 0, 0, 6, 1, 6, 7, 7, 7, 1, 0, 0, 0, 6, 6, 2, 7, 7, 7, 2, 0, 0, 0, 7, 6, 6, 3, 7, 7, 0, 3, 3, 3, 7, 6, 6, 7, 4, 7, 0, 4, 4, 4, 7, 6, 6, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 7, 7, 7, 6, 0, 0, 0, 7, 6, 6, 7, 7, 7, 0, 7, 0, 0, 8, 6, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(35, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3691_valid : lpqSparseCertificateCheck lpqOrder10Cert3691 = true := by
  decide +kernel

theorem lpqOrder10Cert3691_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3691 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3691_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3691.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3691 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3691 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3691 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3691 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3691 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3691 lpqOrder10Cert3691_semantic_valid) s

theorem lpqOrder10Cert3691_real_primal_bound (x : Fin lpqOrder10Cert3691.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3691 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3691 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3691 lpqOrder10Cert3691_valid x h

def lpqOrder10Cert3692 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10616,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 5, 5, 0, 2, 4, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 1, 1, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 6, 7, 7, 3, 7, 0, 1, 3, 3, 3, 6, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 1, 1, 1, 6, 6, 6, 7, 7, 0, 6, 1, 1, 1, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3692_valid : lpqSparseCertificateCheck lpqOrder10Cert3692 = true := by
  decide +kernel

theorem lpqOrder10Cert3692_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3692 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3692_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3692.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3692 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3692 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3692 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3692 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3692 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3692 lpqOrder10Cert3692_semantic_valid) s

theorem lpqOrder10Cert3692_real_primal_bound (x : Fin lpqOrder10Cert3692.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3692 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3692 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3692 lpqOrder10Cert3692_valid x h

def lpqOrder10Cert3693 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10617,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 1, 1, 1, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 7, 7, 0, 2, 2, 2, 2, 5, 7, 7, 3, 7, 1, 2, 3, 3, 3, 5, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 1, 1, 1, 6, 5, 6, 7, 7, 0, 6, 2, 2, 2, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3693_valid : lpqSparseCertificateCheck lpqOrder10Cert3693 = true := by
  decide +kernel

theorem lpqOrder10Cert3693_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3693 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3693_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3693.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3693 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3693 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3693 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3693 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3693 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3693 lpqOrder10Cert3693_semantic_valid) s

theorem lpqOrder10Cert3693_real_primal_bound (x : Fin lpqOrder10Cert3693.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3693 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3693 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3693 lpqOrder10Cert3693_valid x h

def lpqOrder10Cert3694 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10618,
  edges := [(0, 5), (0, 8), (0, 9), (1, 5), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 4, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 3, 3, 1, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 2, 2, 0, 0, 5, 1, 9, 9, 9, 1, 2, 2, 0, 1, 8, 9, 2, 6, 6, 0, 2, 2, 2, 2, 8, 9, 6, 3, 6, 0, 3, 3, 3, 3, 8, 9, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 8, 8, 8, 5, 2, 2, 0, 0, 8, 9, 6, 6, 6, 0, 6, 2, 2, 2, 8, 9, 7, 7, 7, 0, 2, 7, 2, 2, 8, 5, 8, 8, 8, 0, 2, 2, 8, 0, 9, 9, 9, 9, 9, 0, 2, 2, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3694_valid : lpqSparseCertificateCheck lpqOrder10Cert3694 = true := by
  decide +kernel

theorem lpqOrder10Cert3694_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3694 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3694_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3694.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3694 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3694 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3694 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3694 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3694 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3694 lpqOrder10Cert3694_semantic_valid) s

theorem lpqOrder10Cert3694_real_primal_bound (x : Fin lpqOrder10Cert3694.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3694 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3694 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3694 lpqOrder10Cert3694_valid x h

def lpqOrder10Cert3695 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10620,
  edges := [(0, 5), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 4, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 3, 3, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 2, 2, 0, 0, 5, 1, 8, 8, 8, 1, 2, 2, 1, 1, 8, 8, 2, 6, 6, 0, 2, 2, 2, 2, 8, 8, 6, 3, 6, 0, 3, 3, 3, 3, 8, 8, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 8, 8, 8, 5, 2, 2, 0, 0, 8, 8, 6, 6, 6, 0, 6, 2, 2, 2, 8, 8, 7, 7, 7, 0, 2, 7, 2, 2, 8, 8, 8, 8, 8, 0, 2, 2, 8, 0, 9, 9, 9, 9, 9, 0, 2, 2, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3695_valid : lpqSparseCertificateCheck lpqOrder10Cert3695 = true := by
  decide +kernel

theorem lpqOrder10Cert3695_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3695 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3695_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3695.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3695 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3695 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3695 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3695 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3695 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3695 lpqOrder10Cert3695_semantic_valid) s

theorem lpqOrder10Cert3695_real_primal_bound (x : Fin lpqOrder10Cert3695.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3695 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3695 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3695 lpqOrder10Cert3695_valid x h

end Erdos23
