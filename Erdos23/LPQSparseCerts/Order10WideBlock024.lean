module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1152 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3303,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 8, 9, 0, 3, 2, 2, 8, 8, 8, 7, 4, 9, 0, 2, 4, 4, 9, 9, 9, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 7, 8, 9, 0, 2, 8, 0, 9, 9, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1152_valid : lpqSparseCertificateCheck lpqOrder10Cert1152 = true := by
  decide +kernel

theorem lpqOrder10Cert1152_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1152 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1152_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1152.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1152 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1152 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1152 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1152 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1152 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1152 lpqOrder10Cert1152_semantic_valid) s

theorem lpqOrder10Cert1152_real_primal_bound (x : Fin lpqOrder10Cert1152.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1152 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1152 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1152 lpqOrder10Cert1152_valid x h

def lpqOrder10Cert1153 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3304,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 3, 9, 9, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 4, 9, 9, 8, 9, 9, 5, 0, 3, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 3, 8, 8, 8, 9, 8, 9, 0, 2, 8, 0, 9, 9, 8, 9, 9, 9, 0, 3, 0, 9],
  demands := [(2, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1153_valid : lpqSparseCertificateCheck lpqOrder10Cert1153 = true := by
  decide +kernel

theorem lpqOrder10Cert1153_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1153 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1153_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1153.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1153 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1153 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1153 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1153 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1153 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1153 lpqOrder10Cert1153_semantic_valid) s

theorem lpqOrder10Cert1153_real_primal_bound (x : Fin lpqOrder10Cert1153.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1153 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1153 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1153 lpqOrder10Cert1153_valid x h

def lpqOrder10Cert1154 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3305,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 9, 8, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 4, 9, 6, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 9, 8, 9, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 3), (1, 5), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1154_valid : lpqSparseCertificateCheck lpqOrder10Cert1154 = true := by
  decide +kernel

theorem lpqOrder10Cert1154_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1154 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1154_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1154.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1154 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1154 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1154 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1154 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1154 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1154 lpqOrder10Cert1154_semantic_valid) s

theorem lpqOrder10Cert1154_real_primal_bound (x : Fin lpqOrder10Cert1154.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1154 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1154 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1154 lpqOrder10Cert1154_valid x h

def lpqOrder10Cert1155 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3306,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 0, 0, 6, 1, 8, 9, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 9, 9, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 4, 9, 9, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 9, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 9, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1155_valid : lpqSparseCertificateCheck lpqOrder10Cert1155 = true := by
  decide +kernel

theorem lpqOrder10Cert1155_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1155 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1155_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1155.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1155 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1155 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1155 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1155 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1155 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1155 lpqOrder10Cert1155_semantic_valid) s

theorem lpqOrder10Cert1155_real_primal_bound (x : Fin lpqOrder10Cert1155.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1155 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1155 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1155 lpqOrder10Cert1155_valid x h

def lpqOrder10Cert1156 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3310,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 2, 4, 0, 9, 9, 9, 9, 8, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 8, 9, 0, 2, 0, 9],
  demands := [(4, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1156_valid : lpqSparseCertificateCheck lpqOrder10Cert1156 = true := by
  decide +kernel

theorem lpqOrder10Cert1156_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1156 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1156_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1156.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1156 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1156 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1156 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1156 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1156 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1156 lpqOrder10Cert1156_semantic_valid) s

theorem lpqOrder10Cert1156_real_primal_bound (x : Fin lpqOrder10Cert1156.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1156 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1156 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1156 lpqOrder10Cert1156_valid x h

def lpqOrder10Cert1157 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3311,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 2, 4, 4, 9, 9, 9, 9, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1157_valid : lpqSparseCertificateCheck lpqOrder10Cert1157 = true := by
  decide +kernel

theorem lpqOrder10Cert1157_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1157 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1157_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1157.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1157 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1157 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1157 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1157 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1157 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1157 lpqOrder10Cert1157_semantic_valid) s

theorem lpqOrder10Cert1157_real_primal_bound (x : Fin lpqOrder10Cert1157.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1157 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1157 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1157 lpqOrder10Cert1157_valid x h

def lpqOrder10Cert1158 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3315,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 4, 6, 4, 6, 1, 5, 3, 5, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 4, 6, 2, 0, 4, 6, 5, 1, 3, 5, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 4, 6, 4, 6, 2, 0, 5, 5, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 3, 5, 1, 1, 3, 5, 4, 0, 2, 4, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 3, 5, 3, 5, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 4, 6, 1, 8, 7, 8, 9, 1, 2, 0, 4, 8, 6, 2, 7, 8, 9, 0, 2, 2, 4, 8, 6, 7, 3, 8, 9, 0, 3, 2, 4, 8, 6, 8, 7, 4, 9, 0, 2, 4, 4, 8, 6, 8, 7, 9, 5, 0, 2, 4, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 4, 8, 6, 7, 7, 8, 9, 0, 7, 2, 4, 8, 6, 8, 7, 8, 9, 0, 2, 8, 4, 8, 6, 8, 7, 9, 9, 0, 2, 4, 9],
  demands := [(0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25, 49, 25, 25, 25],
  dualCuts := [(4, ((24 : ℚ) / (1 : ℚ))), (70, ((1 : ℚ) / (2 : ℚ))), (280, ((49 : ℚ) / (2 : ℚ))), (478, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((147 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1158_valid : lpqSparseCertificateCheck lpqOrder10Cert1158 = true := by
  decide +kernel

theorem lpqOrder10Cert1158_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1158 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1158_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1158.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1158 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1158 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1158 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1158 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1158 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1158 lpqOrder10Cert1158_semantic_valid) s

theorem lpqOrder10Cert1158_real_primal_bound (x : Fin lpqOrder10Cert1158.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1158 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1158 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1158 lpqOrder10Cert1158_valid x h

def lpqOrder10Cert1159 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3316,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 4, 2, 0, 4, 6, 5, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 4, 4, 6, 2, 0, 5, 5, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 3, 3, 1, 1, 3, 5, 4, 0, 2, 4, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 3, 5, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 4, 6, 1, 8, 7, 8, 9, 1, 2, 1, 4, 8, 8, 2, 7, 8, 9, 0, 2, 2, 4, 8, 8, 7, 3, 8, 9, 0, 3, 2, 4, 8, 8, 8, 7, 4, 9, 0, 2, 4, 4, 8, 8, 8, 7, 9, 5, 0, 2, 4, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 4, 8, 8, 7, 7, 8, 9, 0, 7, 2, 4, 8, 8, 8, 7, 8, 9, 0, 2, 8, 4, 8, 8, 8, 7, 9, 9, 0, 2, 4, 9],
  demands := [(0, 3), (0, 5), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ))), (272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1159_valid : lpqSparseCertificateCheck lpqOrder10Cert1159 = true := by
  decide +kernel

theorem lpqOrder10Cert1159_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1159 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1159_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1159.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1159 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1159 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1159 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1159 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1159 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1159 lpqOrder10Cert1159_semantic_valid) s

theorem lpqOrder10Cert1159_real_primal_bound (x : Fin lpqOrder10Cert1159.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1159 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1159 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1159 lpqOrder10Cert1159_valid x h

def lpqOrder10Cert1160 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3317,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 4, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 4, 2, 4, 3, 3, 1, 1, 3, 5, 4, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 4, 6, 1, 8, 8, 8, 9, 1, 2, 1, 4, 8, 8, 2, 7, 8, 9, 0, 2, 2, 4, 8, 8, 7, 3, 8, 9, 0, 3, 3, 4, 8, 8, 8, 8, 4, 9, 0, 2, 4, 4, 8, 8, 8, 8, 9, 5, 0, 2, 4, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 4, 8, 8, 7, 7, 8, 9, 0, 7, 2, 4, 8, 8, 8, 8, 8, 9, 0, 2, 8, 4, 8, 8, 8, 8, 9, 9, 0, 2, 4, 9],
  demands := [(0, 5), (1, 5), (2, 5), (3, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1160_valid : lpqSparseCertificateCheck lpqOrder10Cert1160 = true := by
  decide +kernel

theorem lpqOrder10Cert1160_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1160 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1160_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1160.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1160 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1160 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1160 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1160 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1160 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1160 lpqOrder10Cert1160_semantic_valid) s

theorem lpqOrder10Cert1160_real_primal_bound (x : Fin lpqOrder10Cert1160.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1160 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1160 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1160 lpqOrder10Cert1160_valid x h

def lpqOrder10Cert1161 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3318,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 3, 1, 1, 3, 3, 4, 0, 4, 2, 3, 3, 3, 3, 1, 1, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 4, 0, 6, 1, 9, 9, 9, 9, 1, 2, 4, 1, 9, 9, 2, 7, 9, 9, 0, 2, 4, 2, 9, 9, 7, 3, 9, 9, 0, 3, 4, 3, 9, 9, 9, 9, 4, 8, 0, 2, 4, 4, 9, 9, 9, 9, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 4, 0, 9, 9, 7, 7, 9, 9, 0, 7, 4, 2, 9, 9, 9, 9, 8, 8, 0, 2, 8, 4, 9, 9, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1161_valid : lpqSparseCertificateCheck lpqOrder10Cert1161 = true := by
  decide +kernel

theorem lpqOrder10Cert1161_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1161 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1161_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1161.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1161 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1161 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1161 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1161 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1161 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1161 lpqOrder10Cert1161_semantic_valid) s

theorem lpqOrder10Cert1161_real_primal_bound (x : Fin lpqOrder10Cert1161.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1161 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1161 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1161 lpqOrder10Cert1161_valid x h

def lpqOrder10Cert1162 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3320,
  edges := [(0, 6), (1, 6), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 5, 3, 5, 1, 4, 4, 2, 2, 0, 3, 5, 3, 5, 1, 4, 4, 2, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 5, 5, 2, 0, 4, 6, 4, 1, 5, 3, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 5, 5, 4, 6, 2, 0, 4, 5, 1, 3, 1, 1, 2, 4, 2, 4, 0, 3, 3, 1, 4, 4, 1, 1, 3, 5, 3, 0, 4, 2, 4, 4, 3, 5, 1, 1, 3, 4, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 8, 0, 2, 4, 6, 6, 1, 9, 7, 9, 8, 1, 2, 4, 6, 6, 6, 2, 7, 9, 8, 9, 2, 4, 2, 6, 6, 7, 3, 9, 8, 9, 3, 4, 2, 6, 6, 9, 7, 4, 8, 9, 2, 4, 4, 6, 6, 9, 7, 8, 5, 9, 2, 5, 4, 6, 6, 9, 7, 9, 8, 6, 2, 4, 6, 6, 6, 7, 7, 9, 8, 9, 7, 4, 2, 6, 6, 9, 7, 8, 8, 9, 2, 8, 4, 6, 6, 9, 7, 9, 8, 9, 2, 4, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 5), (3, 4), (3, 5), (3, 6), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(68, ((24 : ℚ) / (1 : ℚ))), (70, ((1 : ℚ) / (2 : ℚ))), (152, ((49 : ℚ) / (2 : ℚ))), (478, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1162_valid : lpqSparseCertificateCheck lpqOrder10Cert1162 = true := by
  decide +kernel

theorem lpqOrder10Cert1162_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1162 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1162_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1162.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1162 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1162 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1162 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1162 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1162 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1162 lpqOrder10Cert1162_semantic_valid) s

theorem lpqOrder10Cert1162_real_primal_bound (x : Fin lpqOrder10Cert1162.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1162 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1162 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1162 lpqOrder10Cert1162_valid x h

def lpqOrder10Cert1163 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3321,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 3, 1, 2, 2, 0, 2, 4, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 5, 5, 5, 1, 3, 4, 3, 3, 3, 5, 0, 2, 4, 4, 2, 1, 3, 3, 3, 5, 2, 0, 4, 4, 2, 1, 1, 1, 3, 5, 4, 4, 0, 4, 2, 3, 3, 3, 1, 1, 4, 4, 4, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 1, 2, 2, 2, 4, 1, 1, 3, 3, 1, 0],
  parents := [0, 6, 8, 7, 9, 9, 0, 2, 0, 8, 6, 1, 8, 7, 9, 9, 1, 2, 1, 8, 8, 8, 2, 7, 9, 9, 0, 2, 2, 8, 8, 8, 7, 3, 9, 9, 0, 3, 2, 8, 8, 8, 8, 7, 4, 9, 0, 2, 9, 4, 8, 8, 8, 7, 9, 5, 0, 2, 9, 5, 6, 6, 8, 7, 9, 9, 6, 2, 0, 8, 8, 8, 7, 7, 9, 9, 0, 7, 2, 8, 8, 8, 8, 7, 9, 9, 0, 2, 8, 8, 8, 8, 8, 7, 9, 9, 0, 2, 9, 9],
  demands := [(0, 3), (1, 3), (3, 9), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1163_valid : lpqSparseCertificateCheck lpqOrder10Cert1163 = true := by
  decide +kernel

theorem lpqOrder10Cert1163_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1163 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1163_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1163.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1163 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1163 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1163 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1163 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1163 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1163 lpqOrder10Cert1163_semantic_valid) s

theorem lpqOrder10Cert1163_real_primal_bound (x : Fin lpqOrder10Cert1163.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1163 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1163 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1163 lpqOrder10Cert1163_valid x h

def lpqOrder10Cert1164 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3322,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 3, 3, 3, 3, 2, 0, 4, 4, 2, 1, 1, 1, 3, 3, 4, 4, 0, 4, 2, 3, 3, 3, 1, 1, 4, 4, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 3, 3, 1, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 8, 6, 1, 8, 8, 9, 9, 1, 2, 1, 8, 8, 8, 2, 7, 9, 9, 0, 2, 2, 8, 8, 8, 7, 3, 9, 9, 0, 3, 3, 8, 8, 8, 8, 8, 4, 9, 0, 2, 9, 4, 8, 8, 8, 8, 9, 5, 0, 2, 9, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 8, 8, 8, 7, 7, 9, 9, 0, 7, 2, 8, 8, 8, 8, 8, 9, 9, 0, 2, 8, 8, 8, 8, 8, 8, 9, 9, 0, 2, 9, 9],
  demands := [(4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1164_valid : lpqSparseCertificateCheck lpqOrder10Cert1164 = true := by
  decide +kernel

theorem lpqOrder10Cert1164_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1164 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1164_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1164.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1164 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1164 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1164 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1164 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1164 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1164 lpqOrder10Cert1164_semantic_valid) s

theorem lpqOrder10Cert1164_real_primal_bound (x : Fin lpqOrder10Cert1164.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1164 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1164 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1164 lpqOrder10Cert1164_valid x h

def lpqOrder10Cert1165 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3323,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 4, 5, 3, 1, 3, 4, 2, 2, 0, 4, 4, 5, 3, 1, 3, 4, 2, 4, 4, 0, 2, 5, 3, 3, 1, 4, 2, 4, 4, 2, 0, 5, 3, 3, 1, 1, 3, 5, 5, 5, 5, 0, 2, 4, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 3, 1, 3, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 1, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 7, 8, 2, 8, 9, 9, 0, 1, 2, 1, 7, 8, 8, 3, 9, 9, 0, 1, 3, 1, 7, 9, 8, 8, 4, 9, 0, 1, 1, 4, 7, 9, 8, 8, 9, 5, 0, 1, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 1, 7, 7, 8, 8, 9, 9, 0, 7, 1, 1, 7, 8, 8, 8, 9, 9, 0, 1, 8, 1, 7, 9, 8, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (2 : ℚ))), (280, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1165_valid : lpqSparseCertificateCheck lpqOrder10Cert1165 = true := by
  decide +kernel

theorem lpqOrder10Cert1165_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1165 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1165_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1165.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1165 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1165 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1165 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1165 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1165 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1165 lpqOrder10Cert1165_semantic_valid) s

theorem lpqOrder10Cert1165_real_primal_bound (x : Fin lpqOrder10Cert1165.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1165 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1165 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1165 lpqOrder10Cert1165_valid x h

def lpqOrder10Cert1166 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3324,
  edges := [(0, 6), (1, 6), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 3, 4, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 4, 4, 0, 2, 3, 3, 3, 1, 4, 2, 4, 4, 2, 0, 3, 3, 3, 1, 4, 2, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 2, 2, 0, 3, 1, 4, 4, 4, 4, 1, 1, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 9, 4, 6, 6, 1, 7, 7, 9, 9, 1, 9, 4, 6, 6, 6, 2, 7, 9, 9, 9, 2, 4, 7, 6, 6, 7, 3, 9, 9, 9, 3, 4, 7, 6, 6, 7, 7, 4, 8, 9, 9, 4, 4, 6, 6, 7, 7, 8, 5, 9, 9, 5, 5, 6, 6, 7, 7, 9, 9, 6, 9, 4, 6, 6, 6, 7, 7, 9, 9, 9, 7, 4, 7, 6, 6, 7, 7, 8, 8, 9, 9, 8, 4, 6, 6, 7, 7, 9, 9, 9, 9, 4, 9],
  demands := [(0, 2), (0, 3), (0, 8), (1, 2), (1, 3), (1, 8), (2, 8), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ))), (478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1166_valid : lpqSparseCertificateCheck lpqOrder10Cert1166 = true := by
  decide +kernel

theorem lpqOrder10Cert1166_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1166 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1166_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1166.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1166 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1166 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1166 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1166 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1166 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1166 lpqOrder10Cert1166_semantic_valid) s

theorem lpqOrder10Cert1166_real_primal_bound (x : Fin lpqOrder10Cert1166.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1166 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1166 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1166 lpqOrder10Cert1166_valid x h

def lpqOrder10Cert1167 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3325,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 4, 4, 1, 3, 3, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 4, 4, 0, 2, 4, 4, 3, 1, 3, 2, 4, 4, 2, 0, 4, 4, 3, 1, 3, 2, 4, 4, 4, 4, 0, 2, 3, 3, 1, 2, 4, 4, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 1, 3, 3, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 0, 0, 7, 7, 2, 8, 8, 9, 9, 2, 0, 0, 8, 7, 7, 3, 8, 9, 9, 0, 3, 0, 8, 7, 7, 8, 4, 9, 9, 0, 4, 0, 9, 7, 7, 8, 8, 5, 9, 0, 0, 5, 9, 7, 7, 8, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 7, 7, 8, 8, 9, 9, 0, 8, 0, 9, 7, 7, 8, 8, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (2 : ℚ))), (140, ((25 : ℚ) / (2 : ℚ))), (304, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1167_valid : lpqSparseCertificateCheck lpqOrder10Cert1167 = true := by
  decide +kernel

theorem lpqOrder10Cert1167_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1167 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1167_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1167.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1167 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1167 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1167 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1167 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1167 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1167 lpqOrder10Cert1167_semantic_valid) s

theorem lpqOrder10Cert1167_real_primal_bound (x : Fin lpqOrder10Cert1167.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1167 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1167 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1167 lpqOrder10Cert1167_valid x h

def lpqOrder10Cert1168 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3326,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 6, 6, 1, 3, 1, 5, 2, 0, 2, 4, 6, 6, 1, 3, 1, 5, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 4, 2, 0, 2, 2, 5, 1, 3, 1, 6, 6, 4, 2, 0, 2, 7, 3, 5, 1, 6, 6, 4, 2, 2, 0, 7, 3, 5, 1, 1, 1, 3, 5, 7, 7, 0, 4, 2, 6, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 5, 5, 2, 2, 0, 4, 5, 5, 3, 1, 1, 1, 6, 2, 4, 0],
  parents := [0, 6, 8, 7, 9, 9, 0, 2, 0, 3, 6, 1, 8, 7, 9, 9, 1, 2, 1, 3, 8, 8, 2, 7, 9, 9, 0, 2, 2, 3, 8, 8, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 7, 9, 4, 9, 0, 3, 2, 4, 8, 8, 7, 9, 9, 5, 0, 3, 2, 5, 6, 6, 8, 7, 9, 9, 6, 2, 0, 3, 8, 8, 7, 7, 9, 9, 0, 7, 2, 3, 8, 8, 8, 7, 9, 9, 0, 2, 8, 3, 8, 8, 7, 9, 9, 9, 0, 3, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 49, 25, 49, 49, 25, 25, 25, 49, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1168_valid : lpqSparseCertificateCheck lpqOrder10Cert1168 = true := by
  decide +kernel

theorem lpqOrder10Cert1168_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1168 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1168_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1168.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1168 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1168 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1168 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1168 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1168 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1168 lpqOrder10Cert1168_semantic_valid) s

theorem lpqOrder10Cert1168_real_primal_bound (x : Fin lpqOrder10Cert1168.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1168 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1168 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1168 lpqOrder10Cert1168_valid x h

def lpqOrder10Cert1169 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3327,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 4, 4, 0, 2, 3, 5, 3, 1, 2, 4, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 5, 5, 4, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 0, 6, 1, 8, 8, 9, 9, 1, 2, 1, 0, 8, 8, 2, 7, 9, 9, 0, 2, 2, 0, 8, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 6, 8, 8, 4, 9, 0, 2, 0, 4, 9, 6, 8, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 0, 8, 8, 7, 7, 9, 9, 0, 7, 2, 0, 8, 8, 8, 8, 9, 9, 0, 2, 8, 0, 9, 6, 8, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1169_valid : lpqSparseCertificateCheck lpqOrder10Cert1169 = true := by
  decide +kernel

theorem lpqOrder10Cert1169_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1169 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1169_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1169.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1169 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1169 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1169 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1169 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1169 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1169 lpqOrder10Cert1169_semantic_valid) s

theorem lpqOrder10Cert1169_real_primal_bound (x : Fin lpqOrder10Cert1169.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1169 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1169 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1169 lpqOrder10Cert1169_valid x h

def lpqOrder10Cert1170 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3328,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 4, 6, 2, 2, 1, 5, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 4, 6, 2, 0, 4, 6, 5, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 2, 4, 6, 2, 0, 3, 5, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 5, 4, 0, 2, 4, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 3, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 1, 6, 1, 8, 7, 9, 9, 1, 2, 0, 1, 8, 6, 2, 7, 8, 9, 0, 2, 2, 4, 8, 6, 7, 3, 8, 9, 0, 3, 2, 4, 8, 9, 8, 7, 4, 9, 0, 2, 4, 4, 6, 9, 8, 7, 9, 5, 1, 2, 4, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 1, 8, 6, 7, 7, 8, 9, 0, 7, 2, 4, 8, 6, 8, 7, 8, 9, 0, 2, 8, 4, 6, 9, 8, 7, 9, 9, 1, 2, 4, 9],
  demands := [(0, 3), (0, 5), (1, 2), (1, 3), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(70, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1170_valid : lpqSparseCertificateCheck lpqOrder10Cert1170 = true := by
  decide +kernel

theorem lpqOrder10Cert1170_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1170 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1170_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1170.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1170 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1170 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1170 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1170 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1170 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1170 lpqOrder10Cert1170_semantic_valid) s

theorem lpqOrder10Cert1170_real_primal_bound (x : Fin lpqOrder10Cert1170.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1170 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1170 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1170 lpqOrder10Cert1170_valid x h

def lpqOrder10Cert1171 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3329,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 4, 2, 0, 4, 6, 5, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 4, 6, 2, 0, 3, 5, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 5, 4, 0, 2, 4, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 8, 9, 0, 2, 2, 0, 8, 8, 7, 3, 8, 9, 0, 3, 2, 0, 8, 8, 8, 7, 4, 9, 0, 2, 4, 4, 9, 6, 8, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 0, 8, 8, 8, 7, 8, 9, 0, 2, 8, 0, 9, 6, 8, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (1, 5), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1171_valid : lpqSparseCertificateCheck lpqOrder10Cert1171 = true := by
  decide +kernel

theorem lpqOrder10Cert1171_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1171 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1171_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1171.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1171 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1171 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1171 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1171 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1171 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1171 lpqOrder10Cert1171_semantic_valid) s

theorem lpqOrder10Cert1171_real_primal_bound (x : Fin lpqOrder10Cert1171.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1171 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1171 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1171 lpqOrder10Cert1171_valid x h

def lpqOrder10Cert1172 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3330,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 2, 4, 1, 5, 1, 3, 2, 0, 4, 6, 2, 4, 1, 5, 1, 3, 4, 4, 0, 2, 2, 2, 5, 1, 3, 1, 6, 6, 2, 0, 4, 4, 7, 1, 5, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 5, 7, 3, 5, 0, 6, 2, 4, 5, 5, 1, 1, 3, 3, 6, 0, 4, 2, 1, 1, 3, 5, 1, 3, 2, 4, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 9, 7, 8, 9, 0, 2, 0, 4, 6, 1, 9, 7, 8, 9, 1, 2, 1, 4, 8, 8, 2, 7, 9, 9, 0, 2, 4, 2, 8, 8, 7, 3, 9, 9, 0, 3, 4, 2, 8, 8, 9, 7, 4, 9, 0, 2, 4, 4, 8, 8, 9, 7, 9, 5, 0, 2, 4, 5, 6, 6, 9, 7, 8, 9, 6, 2, 0, 4, 8, 8, 7, 7, 9, 9, 0, 7, 4, 2, 8, 8, 9, 7, 8, 9, 0, 2, 8, 4, 8, 8, 9, 7, 9, 9, 0, 2, 4, 9],
  demands := [(0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(68, ((24 : ℚ) / (1 : ℚ))), (342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1172_valid : lpqSparseCertificateCheck lpqOrder10Cert1172 = true := by
  decide +kernel

theorem lpqOrder10Cert1172_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1172 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1172_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1172.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1172 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1172 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1172 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1172 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1172 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1172 lpqOrder10Cert1172_semantic_valid) s

theorem lpqOrder10Cert1172_real_primal_bound (x : Fin lpqOrder10Cert1172.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1172 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1172 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1172 lpqOrder10Cert1172_valid x h

def lpqOrder10Cert1173 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3331,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 2, 6, 1, 8, 7, 8, 9, 1, 2, 1, 2, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 8, 9, 0, 3, 2, 2, 8, 8, 8, 7, 4, 9, 0, 2, 4, 4, 8, 8, 9, 7, 9, 5, 0, 2, 2, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 2, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 7, 8, 9, 0, 2, 8, 2, 8, 8, 9, 7, 9, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 5), (1, 3), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ))), (342, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(7, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1173_valid : lpqSparseCertificateCheck lpqOrder10Cert1173 = true := by
  decide +kernel

theorem lpqOrder10Cert1173_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1173 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1173_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1173.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1173 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1173 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1173 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1173 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1173 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1173 lpqOrder10Cert1173_semantic_valid) s

theorem lpqOrder10Cert1173_real_primal_bound (x : Fin lpqOrder10Cert1173.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1173 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1173 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1173 lpqOrder10Cert1173_valid x h

def lpqOrder10Cert1174 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3332,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 4, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 4, 6, 1, 8, 7, 8, 9, 1, 2, 1, 4, 8, 8, 2, 7, 8, 9, 0, 2, 2, 3, 8, 8, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 4, 8, 8, 7, 9, 9, 5, 0, 3, 4, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 4, 8, 8, 7, 7, 8, 9, 0, 7, 2, 3, 8, 8, 8, 7, 8, 9, 0, 2, 8, 4, 8, 8, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 3), (0, 5), (1, 3), (1, 5), (2, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(340, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1174_valid : lpqSparseCertificateCheck lpqOrder10Cert1174 = true := by
  decide +kernel

theorem lpqOrder10Cert1174_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1174 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1174_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1174.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1174 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1174 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1174 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1174 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1174 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1174 lpqOrder10Cert1174_semantic_valid) s

theorem lpqOrder10Cert1174_real_primal_bound (x : Fin lpqOrder10Cert1174.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1174 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1174 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1174 lpqOrder10Cert1174_valid x h

def lpqOrder10Cert1175 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3333,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 5, 4, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 8, 9, 0, 2, 2, 0, 8, 8, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 2, 4, 4, 9, 6, 8, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 0, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 6, 8, 8, 9, 9, 0, 2, 0, 9],
  demands := [(1, 5), (2, 5), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1175_valid : lpqSparseCertificateCheck lpqOrder10Cert1175 = true := by
  decide +kernel

theorem lpqOrder10Cert1175_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1175 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1175_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1175.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1175 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1175 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1175 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1175 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1175 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1175 lpqOrder10Cert1175_semantic_valid) s

theorem lpqOrder10Cert1175_real_primal_bound (x : Fin lpqOrder10Cert1175.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1175 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1175 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1175 lpqOrder10Cert1175_valid x h

def lpqOrder10Cert1176 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3336,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 2, 2, 1, 5, 1, 3, 2, 0, 6, 8, 4, 4, 1, 7, 3, 5, 4, 6, 0, 2, 2, 2, 5, 1, 3, 1, 6, 8, 2, 0, 4, 4, 7, 1, 5, 3, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 5, 7, 3, 3, 0, 6, 2, 4, 5, 7, 1, 1, 3, 3, 6, 0, 4, 2, 1, 3, 3, 5, 1, 1, 2, 4, 0, 2, 3, 5, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 9, 7, 8, 8, 0, 2, 0, 4, 6, 1, 9, 7, 8, 8, 1, 2, 0, 4, 8, 6, 2, 7, 9, 9, 0, 2, 4, 2, 8, 6, 7, 3, 9, 9, 0, 3, 4, 2, 8, 6, 9, 7, 4, 8, 0, 2, 4, 4, 8, 6, 9, 7, 8, 5, 0, 2, 5, 5, 6, 6, 9, 7, 8, 8, 6, 2, 0, 4, 8, 6, 7, 7, 9, 9, 0, 7, 4, 2, 8, 6, 9, 7, 8, 8, 0, 2, 8, 4, 8, 6, 9, 7, 9, 9, 0, 2, 4, 9],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 49, 81, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(68, ((1 : ℚ) / (1 : ℚ))), (70, ((24 : ℚ) / (1 : ℚ))), (478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((31 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1176_valid : lpqSparseCertificateCheck lpqOrder10Cert1176 = true := by
  decide +kernel

theorem lpqOrder10Cert1176_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1176 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1176_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1176.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1176 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1176 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1176 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1176 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1176 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1176 lpqOrder10Cert1176_semantic_valid) s

theorem lpqOrder10Cert1176_real_primal_bound (x : Fin lpqOrder10Cert1176.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1176 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1176 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1176 lpqOrder10Cert1176_valid x h

def lpqOrder10Cert1177 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3337,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 4, 6, 2, 0, 4, 4, 5, 1, 5, 3, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 3, 4, 0, 4, 2, 1, 3, 3, 5, 1, 1, 2, 4, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 8, 8, 0, 2, 0, 0, 6, 1, 9, 7, 8, 8, 1, 2, 0, 0, 9, 6, 2, 7, 9, 9, 0, 2, 0, 2, 9, 6, 7, 3, 9, 9, 0, 3, 0, 2, 8, 6, 9, 7, 4, 8, 0, 2, 4, 4, 8, 6, 9, 7, 8, 5, 0, 2, 5, 5, 6, 6, 9, 7, 8, 8, 6, 2, 0, 0, 9, 6, 7, 7, 9, 9, 0, 7, 0, 2, 8, 6, 9, 7, 8, 8, 0, 2, 8, 0, 9, 6, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (68, ((49 : ℚ) / (2 : ℚ))), (69, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1177_valid : lpqSparseCertificateCheck lpqOrder10Cert1177 = true := by
  decide +kernel

theorem lpqOrder10Cert1177_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1177 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1177_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1177.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1177 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1177 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1177 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1177 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1177 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1177 lpqOrder10Cert1177_semantic_valid) s

theorem lpqOrder10Cert1177_real_primal_bound (x : Fin lpqOrder10Cert1177.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1177 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1177 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1177 lpqOrder10Cert1177_valid x h

def lpqOrder10Cert1178 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3338,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 2, 2, 1, 5, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 4, 2, 0, 2, 2, 2, 3, 1, 3, 1, 6, 4, 2, 0, 4, 4, 5, 1, 5, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 5, 3, 1, 1, 3, 3, 4, 0, 4, 2, 1, 3, 3, 5, 1, 1, 2, 4, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 8, 8, 0, 2, 0, 1, 6, 1, 9, 7, 9, 9, 1, 2, 0, 1, 6, 9, 2, 7, 9, 9, 1, 2, 4, 2, 6, 9, 7, 3, 9, 9, 1, 3, 4, 2, 8, 9, 9, 7, 4, 8, 0, 2, 4, 4, 8, 9, 9, 7, 8, 5, 0, 2, 5, 5, 6, 6, 9, 7, 8, 8, 6, 2, 0, 1, 6, 9, 7, 7, 9, 9, 1, 7, 4, 2, 8, 6, 9, 7, 8, 8, 0, 2, 8, 4, 6, 9, 9, 7, 9, 9, 1, 2, 4, 9],
  demands := [(0, 2), (0, 3), (1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1178_valid : lpqSparseCertificateCheck lpqOrder10Cert1178 = true := by
  decide +kernel

theorem lpqOrder10Cert1178_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1178 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1178_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1178.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1178 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1178 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1178 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1178 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1178 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1178 lpqOrder10Cert1178_semantic_valid) s

theorem lpqOrder10Cert1178_real_primal_bound (x : Fin lpqOrder10Cert1178.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1178 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1178 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1178 lpqOrder10Cert1178_valid x h

def lpqOrder10Cert1179 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3339,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 4, 2, 0, 4, 4, 5, 1, 5, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 4, 2, 1, 3, 3, 5, 1, 1, 2, 4, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 8, 8, 0, 2, 0, 0, 6, 1, 9, 7, 9, 9, 1, 2, 0, 1, 9, 9, 2, 7, 9, 9, 0, 2, 0, 2, 9, 9, 7, 3, 9, 9, 0, 3, 0, 2, 8, 9, 9, 7, 4, 8, 0, 2, 4, 4, 8, 9, 9, 7, 8, 5, 0, 2, 5, 5, 6, 6, 9, 7, 8, 8, 6, 2, 0, 0, 9, 9, 7, 7, 9, 9, 0, 7, 0, 2, 8, 6, 9, 7, 8, 8, 0, 2, 8, 0, 9, 9, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1179_valid : lpqSparseCertificateCheck lpqOrder10Cert1179 = true := by
  decide +kernel

theorem lpqOrder10Cert1179_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1179 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1179_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1179.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1179 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1179 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1179 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1179 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1179 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1179 lpqOrder10Cert1179_semantic_valid) s

theorem lpqOrder10Cert1179_real_primal_bound (x : Fin lpqOrder10Cert1179.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1179 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1179 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1179 lpqOrder10Cert1179_valid x h

def lpqOrder10Cert1180 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3340,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 5, 1, 3, 2, 0, 6, 6, 4, 4, 1, 7, 3, 5, 4, 6, 0, 2, 2, 2, 5, 1, 3, 1, 4, 6, 2, 0, 2, 2, 5, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 5, 3, 3, 0, 6, 2, 4, 5, 7, 1, 1, 3, 3, 6, 0, 4, 2, 1, 3, 3, 3, 1, 1, 2, 4, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 8, 0, 2, 0, 4, 6, 1, 9, 9, 8, 8, 1, 2, 0, 4, 8, 6, 2, 7, 9, 9, 0, 2, 4, 2, 8, 6, 7, 3, 9, 9, 0, 3, 4, 3, 8, 6, 9, 9, 4, 8, 0, 2, 4, 4, 8, 6, 9, 9, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 8, 8, 6, 2, 0, 4, 8, 6, 7, 7, 9, 9, 0, 7, 4, 2, 8, 6, 9, 9, 8, 8, 0, 2, 8, 4, 8, 6, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 49, 49, 25, 25, 49, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ))), (478, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1180_valid : lpqSparseCertificateCheck lpqOrder10Cert1180 = true := by
  decide +kernel

theorem lpqOrder10Cert1180_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1180 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1180_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1180.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1180 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1180 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1180 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1180 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1180 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1180 lpqOrder10Cert1180_semantic_valid) s

theorem lpqOrder10Cert1180_real_primal_bound (x : Fin lpqOrder10Cert1180.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1180 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1180 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1180 lpqOrder10Cert1180_valid x h

def lpqOrder10Cert1181 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3341,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 3, 4, 0, 4, 2, 1, 3, 3, 3, 1, 1, 2, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 8, 0, 2, 0, 0, 6, 1, 9, 9, 8, 8, 1, 2, 0, 0, 9, 6, 2, 7, 9, 9, 0, 2, 0, 2, 9, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 6, 9, 9, 4, 8, 0, 2, 4, 4, 8, 6, 9, 9, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 8, 8, 6, 2, 0, 0, 9, 6, 7, 7, 9, 9, 0, 7, 0, 2, 8, 6, 9, 9, 8, 8, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1181_valid : lpqSparseCertificateCheck lpqOrder10Cert1181 = true := by
  decide +kernel

theorem lpqOrder10Cert1181_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1181 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1181_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1181.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1181 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1181 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1181 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1181 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1181 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1181 lpqOrder10Cert1181_semantic_valid) s

theorem lpqOrder10Cert1181_real_primal_bound (x : Fin lpqOrder10Cert1181.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1181 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1181 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1181 lpqOrder10Cert1181_valid x h

def lpqOrder10Cert1182 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3342,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 5, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 4, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 5, 3, 1, 1, 3, 3, 4, 0, 4, 2, 1, 3, 3, 3, 1, 1, 2, 4, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 8, 0, 2, 0, 1, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 6, 9, 2, 7, 9, 9, 1, 2, 4, 2, 6, 9, 7, 3, 9, 9, 1, 3, 4, 3, 8, 9, 9, 9, 4, 8, 0, 2, 4, 4, 8, 9, 9, 9, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 8, 8, 6, 2, 0, 1, 6, 9, 7, 7, 9, 9, 1, 7, 4, 2, 8, 6, 9, 9, 8, 8, 0, 2, 8, 4, 6, 9, 9, 9, 9, 9, 1, 2, 4, 9],
  demands := [(0, 2), (0, 3), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1182_valid : lpqSparseCertificateCheck lpqOrder10Cert1182 = true := by
  decide +kernel

theorem lpqOrder10Cert1182_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1182 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1182_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1182.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1182 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1182 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1182 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1182 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1182 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1182 lpqOrder10Cert1182_semantic_valid) s

theorem lpqOrder10Cert1182_real_primal_bound (x : Fin lpqOrder10Cert1182.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1182 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1182 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1182 lpqOrder10Cert1182_valid x h

def lpqOrder10Cert1183 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3343,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 4, 2, 1, 3, 3, 3, 1, 1, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 8, 0, 2, 0, 0, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 9, 9, 2, 7, 9, 9, 0, 2, 0, 2, 9, 9, 7, 3, 9, 9, 0, 3, 0, 3, 8, 9, 9, 9, 4, 8, 0, 2, 4, 4, 8, 9, 9, 9, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 8, 8, 6, 2, 0, 0, 9, 9, 7, 7, 9, 9, 0, 7, 0, 2, 8, 6, 9, 9, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1183_valid : lpqSparseCertificateCheck lpqOrder10Cert1183 = true := by
  decide +kernel

theorem lpqOrder10Cert1183_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1183 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1183_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1183.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1183 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1183 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1183 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1183 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1183 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1183 lpqOrder10Cert1183_semantic_valid) s

theorem lpqOrder10Cert1183_real_primal_bound (x : Fin lpqOrder10Cert1183.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1183 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1183 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1183 lpqOrder10Cert1183_valid x h

def lpqOrder10Cert1184 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3344,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 1, 3, 1, 2, 0, 4, 6, 6, 4, 1, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 4, 6, 2, 0, 2, 4, 5, 5, 1, 3, 4, 6, 2, 2, 0, 4, 5, 5, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 5, 3, 0, 2, 4, 2, 1, 1, 3, 5, 5, 3, 2, 0, 4, 2, 3, 5, 1, 1, 1, 3, 4, 4, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 8, 8, 9, 0, 0, 2, 0, 6, 1, 9, 8, 8, 9, 1, 1, 2, 0, 9, 6, 2, 8, 8, 9, 0, 0, 2, 2, 9, 6, 8, 3, 8, 9, 0, 0, 3, 2, 9, 6, 8, 8, 4, 9, 0, 0, 4, 2, 9, 6, 9, 8, 8, 5, 0, 0, 2, 5, 6, 6, 9, 8, 8, 9, 6, 0, 2, 0, 7, 7, 9, 8, 8, 9, 0, 7, 2, 0, 9, 6, 8, 8, 8, 9, 0, 0, 8, 2, 9, 6, 9, 8, 8, 9, 0, 0, 2, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (142, ((49 : ℚ) / (2 : ℚ))), (414, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1184_valid : lpqSparseCertificateCheck lpqOrder10Cert1184 = true := by
  decide +kernel

theorem lpqOrder10Cert1184_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1184 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1184_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1184.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1184 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1184 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1184 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1184 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1184 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1184 lpqOrder10Cert1184_semantic_valid) s

theorem lpqOrder10Cert1184_real_primal_bound (x : Fin lpqOrder10Cert1184.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1184 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1184 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1184 lpqOrder10Cert1184_valid x h

def lpqOrder10Cert1185 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3350,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 7), (4, 8), (5, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 3, 3, 4, 4, 1, 2, 3, 1, 3, 3, 0, 2, 5, 5, 4, 1, 4, 2, 3, 3, 2, 0, 5, 5, 4, 1, 4, 2, 2, 4, 5, 5, 0, 2, 3, 4, 1, 3, 2, 4, 5, 5, 2, 0, 3, 4, 1, 3, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 2, 1, 1, 4, 4, 3, 0, 3, 1, 1, 3, 4, 4, 1, 1, 2, 3, 0, 2, 1, 1, 2, 2, 3, 3, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 9, 0, 0, 6, 1, 7, 7, 8, 8, 1, 9, 0, 1, 9, 9, 2, 7, 8, 8, 0, 2, 0, 7, 9, 9, 7, 3, 8, 8, 0, 3, 0, 7, 8, 6, 7, 7, 4, 8, 0, 9, 4, 0, 8, 6, 7, 7, 8, 5, 0, 9, 5, 0, 6, 6, 7, 7, 8, 8, 6, 9, 0, 0, 9, 9, 7, 7, 8, 8, 0, 7, 0, 7, 8, 6, 7, 7, 8, 8, 0, 9, 8, 0, 9, 9, 7, 7, 8, 8, 0, 9, 0, 9],
  demands := [(1, 4), (1, 5), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(327, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1185_valid : lpqSparseCertificateCheck lpqOrder10Cert1185 = true := by
  decide +kernel

theorem lpqOrder10Cert1185_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1185 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1185_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1185.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1185 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1185 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1185 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1185 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1185 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1185 lpqOrder10Cert1185_semantic_valid) s

theorem lpqOrder10Cert1185_real_primal_bound (x : Fin lpqOrder10Cert1185.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1185 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1185 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1185 lpqOrder10Cert1185_valid x h

def lpqOrder10Cert1186 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3351,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 3, 3, 5, 5, 2, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 4, 4, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 8, 9, 9, 0, 2, 2, 6, 6, 8, 8, 3, 9, 9, 1, 2, 3, 6, 6, 6, 7, 8, 4, 9, 9, 0, 1, 4, 6, 6, 7, 8, 9, 5, 9, 0, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 6, 7, 6, 7, 8, 9, 9, 0, 7, 2, 6, 6, 8, 8, 8, 9, 9, 1, 2, 8, 6, 6, 6, 7, 8, 9, 9, 9, 0, 1, 9],
  demands := [(0, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1186_valid : lpqSparseCertificateCheck lpqOrder10Cert1186 = true := by
  decide +kernel

theorem lpqOrder10Cert1186_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1186 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1186_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1186.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1186 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1186 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1186 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1186 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1186 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1186 lpqOrder10Cert1186_semantic_valid) s

theorem lpqOrder10Cert1186_real_primal_bound (x : Fin lpqOrder10Cert1186.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1186 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1186 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1186 lpqOrder10Cert1186_valid x h

def lpqOrder10Cert1187 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3352,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 3, 3, 2, 4, 1, 2, 3, 1, 3, 3, 0, 2, 3, 5, 4, 1, 4, 2, 3, 3, 2, 0, 3, 5, 4, 1, 4, 2, 2, 2, 3, 3, 0, 2, 3, 2, 1, 1, 2, 4, 5, 5, 2, 0, 3, 4, 1, 3, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 2, 1, 1, 2, 4, 3, 0, 3, 1, 1, 3, 4, 4, 1, 1, 2, 3, 0, 2, 1, 1, 2, 2, 1, 3, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 9, 0, 0, 6, 1, 7, 7, 9, 8, 1, 9, 0, 1, 9, 9, 2, 7, 9, 8, 0, 2, 0, 7, 9, 9, 7, 3, 9, 8, 0, 3, 0, 7, 8, 9, 7, 7, 4, 8, 0, 9, 4, 4, 8, 6, 7, 7, 8, 5, 0, 9, 5, 0, 6, 6, 7, 7, 8, 8, 6, 9, 0, 0, 9, 9, 7, 7, 9, 8, 0, 7, 0, 7, 8, 6, 7, 7, 8, 8, 0, 9, 8, 0, 9, 9, 7, 7, 9, 8, 0, 9, 0, 9],
  demands := [(1, 5), (2, 6), (2, 8), (3, 6), (3, 8), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1187_valid : lpqSparseCertificateCheck lpqOrder10Cert1187 = true := by
  decide +kernel

theorem lpqOrder10Cert1187_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1187 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1187_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1187.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1187 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1187 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1187 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1187 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1187 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1187 lpqOrder10Cert1187_semantic_valid) s

theorem lpqOrder10Cert1187_real_primal_bound (x : Fin lpqOrder10Cert1187.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1187 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1187 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1187 lpqOrder10Cert1187_valid x h

def lpqOrder10Cert1188 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3353,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 5, 5, 4, 4, 1, 4, 3, 3, 3, 5, 0, 2, 3, 3, 4, 1, 4, 2, 3, 5, 2, 0, 3, 3, 4, 1, 4, 2, 2, 4, 3, 3, 0, 2, 3, 2, 1, 1, 2, 4, 3, 3, 2, 0, 3, 2, 1, 1, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 4, 1, 1, 2, 2, 3, 0, 3, 1, 1, 3, 4, 4, 1, 1, 2, 3, 0, 2, 1, 3, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 9, 0, 0, 6, 1, 7, 7, 8, 8, 1, 9, 0, 0, 9, 6, 2, 7, 9, 9, 0, 2, 0, 7, 9, 6, 7, 3, 9, 9, 0, 3, 0, 7, 8, 6, 7, 7, 4, 8, 0, 9, 4, 4, 8, 6, 7, 7, 8, 5, 0, 9, 5, 5, 6, 6, 7, 7, 8, 8, 6, 9, 0, 0, 9, 6, 7, 7, 9, 9, 0, 7, 0, 7, 8, 6, 7, 7, 8, 8, 0, 9, 8, 0, 9, 6, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(1, 4), (1, 5), (1, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1188_valid : lpqSparseCertificateCheck lpqOrder10Cert1188 = true := by
  decide +kernel

theorem lpqOrder10Cert1188_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1188 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1188_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1188.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1188 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1188 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1188 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1188 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1188 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1188 lpqOrder10Cert1188_semantic_valid) s

theorem lpqOrder10Cert1188_real_primal_bound (x : Fin lpqOrder10Cert1188.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1188 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1188 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1188 lpqOrder10Cert1188_valid x h

def lpqOrder10Cert1189 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3354,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 5, 5, 2, 2, 1, 4, 1, 3, 2, 0, 3, 3, 2, 2, 1, 2, 3, 1, 5, 3, 0, 2, 3, 3, 4, 1, 4, 2, 5, 3, 2, 0, 3, 3, 4, 1, 4, 2, 2, 2, 3, 3, 0, 2, 3, 2, 1, 1, 2, 2, 3, 3, 2, 0, 3, 2, 1, 1, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 4, 2, 1, 1, 2, 2, 3, 0, 3, 1, 1, 3, 4, 4, 1, 1, 2, 3, 0, 2, 3, 1, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 9, 0, 1, 6, 1, 7, 7, 9, 9, 1, 9, 0, 1, 6, 9, 2, 7, 9, 9, 1, 2, 4, 7, 6, 9, 7, 3, 9, 9, 1, 3, 4, 7, 8, 9, 7, 7, 4, 8, 0, 9, 4, 4, 8, 9, 7, 7, 8, 5, 0, 9, 5, 5, 6, 6, 7, 7, 8, 8, 6, 9, 0, 1, 6, 9, 7, 7, 9, 9, 1, 7, 4, 7, 8, 6, 7, 7, 8, 8, 0, 9, 8, 4, 6, 9, 7, 7, 9, 9, 1, 9, 4, 9],
  demands := [(0, 7), (2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1189_valid : lpqSparseCertificateCheck lpqOrder10Cert1189 = true := by
  decide +kernel

theorem lpqOrder10Cert1189_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1189 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1189_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1189.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1189 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1189 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1189 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1189 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1189 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1189 lpqOrder10Cert1189_semantic_valid) s

theorem lpqOrder10Cert1189_real_primal_bound (x : Fin lpqOrder10Cert1189.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1189 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1189 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1189 lpqOrder10Cert1189_valid x h

def lpqOrder10Cert1190 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3355,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9), (7, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 2, 1, 1, 2, 0, 3, 3, 2, 2, 1, 2, 3, 1, 3, 3, 0, 2, 3, 3, 4, 1, 4, 2, 3, 3, 2, 0, 3, 3, 4, 1, 4, 2, 2, 2, 3, 3, 0, 2, 3, 2, 1, 1, 2, 2, 3, 3, 2, 0, 3, 2, 1, 1, 1, 1, 4, 4, 3, 3, 0, 3, 2, 2, 2, 2, 1, 1, 2, 2, 3, 0, 3, 1, 1, 3, 4, 4, 1, 1, 2, 3, 0, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 9, 0, 0, 6, 1, 7, 7, 9, 9, 1, 9, 0, 1, 9, 9, 2, 7, 9, 9, 0, 2, 0, 7, 9, 9, 7, 3, 9, 9, 0, 3, 0, 7, 8, 9, 7, 7, 4, 8, 0, 9, 4, 4, 8, 9, 7, 7, 8, 5, 0, 9, 5, 5, 6, 6, 7, 7, 8, 8, 6, 9, 0, 0, 9, 9, 7, 7, 9, 9, 0, 7, 0, 7, 8, 6, 7, 7, 8, 8, 0, 9, 8, 0, 9, 9, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(2, 6), (2, 8), (3, 6), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1190_valid : lpqSparseCertificateCheck lpqOrder10Cert1190 = true := by
  decide +kernel

theorem lpqOrder10Cert1190_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1190 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1190_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1190.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1190 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1190 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1190 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1190 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1190 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1190 lpqOrder10Cert1190_semantic_valid) s

theorem lpqOrder10Cert1190_real_primal_bound (x : Fin lpqOrder10Cert1190.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1190 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1190 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1190 lpqOrder10Cert1190_valid x h

def lpqOrder10Cert1191 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3359,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 4, 3, 3, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 1, 0, 0, 8, 6, 2, 8, 8, 9, 0, 0, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (142, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1191_valid : lpqSparseCertificateCheck lpqOrder10Cert1191 = true := by
  decide +kernel

theorem lpqOrder10Cert1191_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1191 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1191_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1191.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1191 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1191 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1191 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1191 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1191 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1191 lpqOrder10Cert1191_semantic_valid) s

theorem lpqOrder10Cert1191_real_primal_bound (x : Fin lpqOrder10Cert1191.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1191 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1191 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1191 lpqOrder10Cert1191_valid x h

def lpqOrder10Cert1192 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3360,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 5, 3, 1, 2, 2, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 5, 5, 4, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 0, 6, 1, 8, 8, 9, 9, 1, 2, 1, 1, 8, 8, 2, 7, 9, 9, 0, 2, 2, 0, 8, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 8, 8, 4, 9, 0, 2, 0, 4, 9, 9, 8, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 0, 8, 8, 7, 7, 9, 9, 0, 7, 2, 0, 8, 8, 8, 8, 9, 9, 0, 2, 8, 0, 9, 9, 8, 8, 9, 9, 0, 2, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1192_valid : lpqSparseCertificateCheck lpqOrder10Cert1192 = true := by
  decide +kernel

theorem lpqOrder10Cert1192_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1192 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1192_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1192.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1192 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1192 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1192 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1192 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1192 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1192 lpqOrder10Cert1192_semantic_valid) s

theorem lpqOrder10Cert1192_real_primal_bound (x : Fin lpqOrder10Cert1192.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1192 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1192 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1192 lpqOrder10Cert1192_valid x h

def lpqOrder10Cert1193 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3361,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 4, 2, 0, 4, 6, 5, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 4, 6, 2, 0, 3, 5, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 5, 4, 0, 2, 4, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 0, 8, 8, 7, 3, 8, 9, 0, 3, 2, 0, 8, 8, 8, 7, 4, 9, 0, 2, 4, 4, 9, 9, 8, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 0, 8, 8, 8, 7, 8, 9, 0, 2, 8, 0, 9, 9, 8, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1193_valid : lpqSparseCertificateCheck lpqOrder10Cert1193 = true := by
  decide +kernel

theorem lpqOrder10Cert1193_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1193 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1193_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1193.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1193 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1193 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1193 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1193 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1193 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1193 lpqOrder10Cert1193_semantic_valid) s

theorem lpqOrder10Cert1193_real_primal_bound (x : Fin lpqOrder10Cert1193.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1193 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1193 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1193 lpqOrder10Cert1193_valid x h

def lpqOrder10Cert1194 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3362,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 2, 6, 1, 8, 7, 8, 9, 1, 2, 1, 2, 8, 8, 2, 7, 8, 9, 0, 2, 2, 2, 8, 8, 7, 3, 9, 9, 0, 3, 2, 3, 8, 8, 8, 9, 4, 9, 0, 2, 4, 4, 8, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 2, 8, 8, 7, 7, 8, 9, 0, 7, 2, 2, 8, 8, 8, 7, 8, 9, 0, 2, 8, 2, 8, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 5), (1, 3), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(342, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1194_valid : lpqSparseCertificateCheck lpqOrder10Cert1194 = true := by
  decide +kernel

theorem lpqOrder10Cert1194_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1194 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1194_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1194.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1194 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1194 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1194 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1194 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1194 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1194 lpqOrder10Cert1194_semantic_valid) s

theorem lpqOrder10Cert1194_real_primal_bound (x : Fin lpqOrder10Cert1194.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1194 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1194 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1194 lpqOrder10Cert1194_valid x h

def lpqOrder10Cert1195 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3363,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 5, 4, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 1, 8, 8, 2, 7, 8, 9, 0, 2, 2, 0, 8, 8, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 2, 4, 4, 9, 9, 8, 8, 9, 5, 0, 2, 0, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 8, 9, 0, 7, 2, 0, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 9, 8, 8, 9, 9, 0, 2, 0, 9],
  demands := [(2, 5), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1195_valid : lpqSparseCertificateCheck lpqOrder10Cert1195 = true := by
  decide +kernel

theorem lpqOrder10Cert1195_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1195 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1195_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1195.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1195 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1195 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1195 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1195 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1195 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1195 lpqOrder10Cert1195_semantic_valid) s

theorem lpqOrder10Cert1195_real_primal_bound (x : Fin lpqOrder10Cert1195.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1195 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1195 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1195 lpqOrder10Cert1195_valid x h

def lpqOrder10Cert1196 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3365,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 2, 2, 1, 5, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 4, 6, 2, 0, 4, 4, 5, 1, 5, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 3, 4, 0, 4, 2, 1, 1, 3, 5, 1, 1, 2, 4, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 8, 8, 0, 2, 0, 0, 6, 1, 9, 7, 8, 8, 1, 2, 1, 0, 9, 6, 2, 7, 9, 9, 0, 2, 0, 2, 9, 6, 7, 3, 9, 9, 0, 3, 0, 2, 8, 8, 9, 7, 4, 8, 0, 2, 4, 4, 8, 8, 9, 7, 8, 5, 0, 2, 5, 5, 6, 6, 9, 7, 8, 8, 6, 2, 0, 0, 9, 6, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 9, 7, 8, 8, 0, 2, 8, 0, 9, 6, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1196_valid : lpqSparseCertificateCheck lpqOrder10Cert1196 = true := by
  decide +kernel

theorem lpqOrder10Cert1196_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1196 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1196_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1196.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1196 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1196 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1196 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1196 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1196 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1196 lpqOrder10Cert1196_semantic_valid) s

theorem lpqOrder10Cert1196_real_primal_bound (x : Fin lpqOrder10Cert1196.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1196 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1196 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1196 lpqOrder10Cert1196_valid x h

def lpqOrder10Cert1197 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3366,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 4, 2, 0, 4, 4, 5, 1, 5, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 4, 2, 1, 1, 3, 5, 1, 1, 2, 4, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 8, 8, 0, 2, 0, 0, 6, 1, 9, 7, 8, 8, 1, 2, 1, 1, 9, 9, 2, 7, 9, 9, 0, 2, 0, 2, 9, 9, 7, 3, 9, 9, 0, 3, 0, 2, 8, 8, 9, 7, 4, 8, 0, 2, 4, 4, 8, 8, 9, 7, 8, 5, 0, 2, 5, 5, 6, 6, 9, 7, 8, 8, 6, 2, 0, 0, 9, 9, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 9, 7, 8, 8, 0, 2, 8, 0, 9, 9, 9, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1197_valid : lpqSparseCertificateCheck lpqOrder10Cert1197 = true := by
  decide +kernel

theorem lpqOrder10Cert1197_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1197 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1197_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1197.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1197 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1197 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1197 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1197 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1197 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1197 lpqOrder10Cert1197_semantic_valid) s

theorem lpqOrder10Cert1197_real_primal_bound (x : Fin lpqOrder10Cert1197.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1197 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1197 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1197 lpqOrder10Cert1197_valid x h

def lpqOrder10Cert1198 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3367,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 5, 1, 3, 2, 0, 4, 4, 2, 2, 1, 5, 1, 3, 4, 4, 0, 2, 2, 2, 5, 1, 3, 1, 4, 4, 2, 0, 2, 2, 5, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 5, 3, 3, 0, 6, 2, 4, 5, 5, 1, 1, 3, 3, 6, 0, 4, 2, 1, 1, 3, 3, 1, 1, 2, 4, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 8, 0, 2, 0, 4, 6, 1, 9, 9, 8, 8, 1, 2, 1, 4, 8, 8, 2, 7, 9, 9, 0, 2, 4, 2, 8, 8, 7, 3, 9, 9, 0, 3, 4, 3, 8, 8, 9, 9, 4, 8, 0, 2, 4, 4, 8, 8, 9, 9, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 8, 8, 6, 2, 0, 4, 8, 8, 7, 7, 9, 9, 0, 7, 4, 2, 8, 8, 9, 9, 8, 8, 0, 2, 8, 4, 8, 8, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(326, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1198_valid : lpqSparseCertificateCheck lpqOrder10Cert1198 = true := by
  decide +kernel

theorem lpqOrder10Cert1198_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1198 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1198_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1198.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1198 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1198 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1198 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1198 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1198 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1198 lpqOrder10Cert1198_semantic_valid) s

theorem lpqOrder10Cert1198_real_primal_bound (x : Fin lpqOrder10Cert1198.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1198 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1198 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1198 lpqOrder10Cert1198_valid x h

def lpqOrder10Cert1199 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3368,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 2, 2, 1, 5, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 3, 4, 0, 4, 2, 1, 1, 3, 3, 1, 1, 2, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 8, 8, 0, 2, 0, 0, 6, 1, 9, 9, 8, 8, 1, 2, 1, 0, 9, 6, 2, 7, 9, 9, 0, 2, 0, 2, 9, 6, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 2, 4, 4, 8, 8, 9, 9, 8, 5, 0, 2, 5, 5, 6, 6, 9, 9, 8, 8, 6, 2, 0, 0, 9, 6, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 9, 9, 8, 8, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1199_valid : lpqSparseCertificateCheck lpqOrder10Cert1199 = true := by
  decide +kernel

theorem lpqOrder10Cert1199_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1199 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1199_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1199.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1199 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1199 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1199 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1199 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1199 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1199 lpqOrder10Cert1199_semantic_valid) s

theorem lpqOrder10Cert1199_real_primal_bound (x : Fin lpqOrder10Cert1199.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1199 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1199 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1199 lpqOrder10Cert1199_valid x h

end Erdos23
