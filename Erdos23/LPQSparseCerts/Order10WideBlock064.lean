module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3072 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9127,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 1, 0, 6, 1, 8, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 7, 7, 7, 5, 0, 0, 1, 0, 6, 6, 7, 7, 7, 0, 6, 0, 1, 0, 7, 6, 7, 7, 7, 0, 0, 7, 2, 0, 6, 8, 8, 8, 8, 0, 1, 2, 8, 2, 9, 6, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3072_valid : lpqSparseCertificateCheck lpqOrder10Cert3072 = true := by
  decide +kernel

theorem lpqOrder10Cert3072_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3072 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3072_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3072.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3072 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3072 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3072 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3072 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3072 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3072 lpqOrder10Cert3072_semantic_valid) s

theorem lpqOrder10Cert3072_real_primal_bound (x : Fin lpqOrder10Cert3072.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3072 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3072 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3072 lpqOrder10Cert3072_valid x h

def lpqOrder10Cert3073 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9128,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 3, 1, 3, 3, 2, 3, 3, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 3, 3, 0],
  parents := [0, 5, 7, 6, 9, 0, 9, 0, 0, 5, 5, 1, 7, 6, 9, 1, 9, 1, 1, 5, 7, 7, 2, 6, 9, 9, 2, 2, 2, 6, 7, 7, 6, 3, 9, 9, 3, 2, 2, 6, 5, 5, 6, 6, 4, 9, 9, 0, 0, 4, 5, 5, 7, 6, 9, 5, 9, 0, 0, 5, 7, 7, 6, 6, 9, 9, 6, 2, 2, 6, 7, 7, 7, 6, 9, 0, 2, 7, 0, 5, 8, 8, 8, 6, 9, 0, 2, 0, 8, 5, 5, 5, 6, 6, 9, 9, 9, 0, 0, 9],
  demands := [(0, 3), (1, 3), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3073_valid : lpqSparseCertificateCheck lpqOrder10Cert3073 = true := by
  decide +kernel

theorem lpqOrder10Cert3073_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3073 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3073_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3073.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3073 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3073 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3073 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3073 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3073 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3073 lpqOrder10Cert3073_semantic_valid) s

theorem lpqOrder10Cert3073_real_primal_bound (x : Fin lpqOrder10Cert3073.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3073 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3073 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3073 lpqOrder10Cert3073_valid x h

def lpqOrder10Cert3074 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9129,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 4, 3, 1, 1, 1, 3, 2, 2, 4, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 6, 9, 0, 1, 1, 1, 1, 8, 6, 2, 6, 9, 0, 2, 2, 2, 1, 8, 6, 6, 3, 9, 0, 3, 3, 3, 1, 9, 9, 8, 8, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 6, 9, 0, 6, 1, 1, 1, 8, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 8, 8, 9, 0, 1, 1, 0, 9],
  demands := [(2, 4), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3074_valid : lpqSparseCertificateCheck lpqOrder10Cert3074 = true := by
  decide +kernel

theorem lpqOrder10Cert3074_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3074 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3074_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3074.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3074 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3074 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3074 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3074 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3074 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3074 lpqOrder10Cert3074_semantic_valid) s

theorem lpqOrder10Cert3074_real_primal_bound (x : Fin lpqOrder10Cert3074.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3074 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3074 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3074 lpqOrder10Cert3074_valid x h

def lpqOrder10Cert3075 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9130,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 8, 0, 1, 1, 1, 3, 8, 6, 2, 6, 8, 0, 2, 2, 2, 3, 9, 6, 6, 3, 9, 0, 3, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 8, 0, 6, 1, 1, 3, 8, 7, 7, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 8, 8, 9, 9, 0, 3, 3, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3075_valid : lpqSparseCertificateCheck lpqOrder10Cert3075 = true := by
  decide +kernel

theorem lpqOrder10Cert3075_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3075 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3075_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3075.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3075 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3075 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3075 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3075 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3075 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3075 lpqOrder10Cert3075_semantic_valid) s

theorem lpqOrder10Cert3075_real_primal_bound (x : Fin lpqOrder10Cert3075.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3075 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3075 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3075 lpqOrder10Cert3075_valid x h

def lpqOrder10Cert3076 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9131,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 1, 8, 6, 6, 3, 8, 0, 3, 3, 3, 1, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 8, 8, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3076_valid : lpqSparseCertificateCheck lpqOrder10Cert3076 = true := by
  decide +kernel

theorem lpqOrder10Cert3076_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3076 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3076_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3076.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3076 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3076 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3076 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3076 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3076 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3076 lpqOrder10Cert3076_semantic_valid) s

theorem lpqOrder10Cert3076_real_primal_bound (x : Fin lpqOrder10Cert3076.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3076 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3076 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3076 lpqOrder10Cert3076_valid x h

def lpqOrder10Cert3077 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9137,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 9, 7, 7, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 9, 0, 2, 2, 2, 7, 6, 7, 3, 7, 9, 0, 3, 3, 0, 7, 6, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 7, 7, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 7, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3077_valid : lpqSparseCertificateCheck lpqOrder10Cert3077 = true := by
  decide +kernel

theorem lpqOrder10Cert3077_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3077 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3077_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3077.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3077 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3077 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3077 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3077 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3077 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3077 lpqOrder10Cert3077_semantic_valid) s

theorem lpqOrder10Cert3077_real_primal_bound (x : Fin lpqOrder10Cert3077.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3077 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3077 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3077 lpqOrder10Cert3077_valid x h

def lpqOrder10Cert3078 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9138,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 1, 3, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 7, 7, 0, 2, 1, 1, 1, 8, 7, 6, 3, 7, 0, 1, 3, 3, 3, 8, 7, 6, 7, 4, 0, 1, 4, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 6, 7, 7, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 0, 9, 9, 6, 9, 9, 0, 1, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3078_valid : lpqSparseCertificateCheck lpqOrder10Cert3078 = true := by
  decide +kernel

theorem lpqOrder10Cert3078_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3078 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3078_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3078.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3078 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3078 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3078 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3078 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3078 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3078 lpqOrder10Cert3078_semantic_valid) s

theorem lpqOrder10Cert3078_real_primal_bound (x : Fin lpqOrder10Cert3078.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3078 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3078 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3078 lpqOrder10Cert3078_valid x h

def lpqOrder10Cert3079 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9139,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 4, 5, 1, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 6, 8, 0, 1, 1, 0, 1, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 2, 8, 6, 6, 3, 8, 0, 3, 3, 1, 1, 8, 8, 8, 6, 4, 0, 1, 1, 4, 4, 5, 8, 8, 6, 8, 5, 1, 1, 0, 1, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 6, 8, 0, 1, 1, 8, 1, 8, 9, 9, 6, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3079_valid : lpqSparseCertificateCheck lpqOrder10Cert3079 = true := by
  decide +kernel

theorem lpqOrder10Cert3079_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3079 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3079_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3079.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3079 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3079 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3079 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3079 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3079 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3079 lpqOrder10Cert3079_semantic_valid) s

theorem lpqOrder10Cert3079_real_primal_bound (x : Fin lpqOrder10Cert3079.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3079 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3079 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3079 lpqOrder10Cert3079_valid x h

def lpqOrder10Cert3080 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9141,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 2, 8, 6, 6, 3, 8, 0, 3, 3, 3, 1, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 1, 8, 9, 9, 6, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3080_valid : lpqSparseCertificateCheck lpqOrder10Cert3080 = true := by
  decide +kernel

theorem lpqOrder10Cert3080_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3080 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3080_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3080.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3080 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3080 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3080 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3080 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3080 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3080 lpqOrder10Cert3080_semantic_valid) s

theorem lpqOrder10Cert3080_real_primal_bound (x : Fin lpqOrder10Cert3080.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3080 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3080 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3080 lpqOrder10Cert3080_valid x h

def lpqOrder10Cert3081 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9143,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 7, 7, 7, 9, 1, 0, 0, 0, 7, 6, 2, 7, 7, 9, 0, 2, 2, 2, 7, 6, 7, 3, 7, 9, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 4, 0, 9, 6, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3081_valid : lpqSparseCertificateCheck lpqOrder10Cert3081 = true := by
  decide +kernel

theorem lpqOrder10Cert3081_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3081 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3081_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3081.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3081 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3081 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3081 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3081 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3081 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3081 lpqOrder10Cert3081_semantic_valid) s

theorem lpqOrder10Cert3081_real_primal_bound (x : Fin lpqOrder10Cert3081.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3081 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3081 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3081 lpqOrder10Cert3081_valid x h

def lpqOrder10Cert3082 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9144,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 2, 9, 6, 6, 3, 9, 0, 3, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3082_valid : lpqSparseCertificateCheck lpqOrder10Cert3082 = true := by
  decide +kernel

theorem lpqOrder10Cert3082_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3082 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3082_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3082.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3082 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3082 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3082 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3082 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3082 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3082 lpqOrder10Cert3082_semantic_valid) s

theorem lpqOrder10Cert3082_real_primal_bound (x : Fin lpqOrder10Cert3082.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3082 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3082 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3082 lpqOrder10Cert3082_valid x h

def lpqOrder10Cert3083 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9148,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 1, 3, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 7, 0, 1, 0, 0, 0, 7, 1, 6, 7, 7, 0, 1, 1, 1, 1, 7, 6, 2, 7, 7, 0, 2, 1, 1, 1, 7, 7, 6, 3, 7, 0, 1, 3, 3, 3, 7, 7, 6, 7, 4, 0, 1, 4, 4, 4, 5, 7, 6, 7, 7, 5, 1, 0, 0, 0, 7, 6, 6, 7, 7, 0, 6, 1, 1, 1, 7, 7, 6, 7, 7, 0, 1, 7, 0, 0, 8, 8, 6, 8, 8, 0, 1, 0, 8, 0, 9, 9, 6, 9, 9, 0, 1, 0, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3083_valid : lpqSparseCertificateCheck lpqOrder10Cert3083 = true := by
  decide +kernel

theorem lpqOrder10Cert3083_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3083 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3083_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3083.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3083 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3083 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3083 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3083 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3083 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3083 lpqOrder10Cert3083_semantic_valid) s

theorem lpqOrder10Cert3083_real_primal_bound (x : Fin lpqOrder10Cert3083.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3083 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3083 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3083 lpqOrder10Cert3083_valid x h

def lpqOrder10Cert3084 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9150,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 6, 8, 0, 1, 1, 1, 1, 9, 6, 2, 6, 8, 0, 2, 2, 2, 2, 9, 6, 6, 3, 8, 0, 3, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 6, 8, 0, 6, 1, 1, 1, 9, 7, 7, 7, 8, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3084_valid : lpqSparseCertificateCheck lpqOrder10Cert3084 = true := by
  decide +kernel

theorem lpqOrder10Cert3084_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3084 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3084_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3084.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3084 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3084 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3084 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3084 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3084 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3084 lpqOrder10Cert3084_semantic_valid) s

theorem lpqOrder10Cert3084_real_primal_bound (x : Fin lpqOrder10Cert3084.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3084 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3084 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3084 lpqOrder10Cert3084_valid x h

def lpqOrder10Cert3085 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9152,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 2, 8, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3085_valid : lpqSparseCertificateCheck lpqOrder10Cert3085 = true := by
  decide +kernel

theorem lpqOrder10Cert3085_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3085 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3085_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3085.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3085 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3085 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3085 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3085 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3085 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3085 lpqOrder10Cert3085_semantic_valid) s

theorem lpqOrder10Cert3085_real_primal_bound (x : Fin lpqOrder10Cert3085.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3085 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3085 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3085 lpqOrder10Cert3085_valid x h

def lpqOrder10Cert3086 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9155,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 6, 9, 0, 1, 1, 1, 1, 7, 6, 2, 6, 9, 0, 2, 2, 2, 2, 7, 6, 6, 3, 9, 0, 3, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 6, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3086_valid : lpqSparseCertificateCheck lpqOrder10Cert3086 = true := by
  decide +kernel

theorem lpqOrder10Cert3086_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3086 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3086_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3086.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3086 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3086 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3086 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3086 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3086 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3086 lpqOrder10Cert3086_semantic_valid) s

theorem lpqOrder10Cert3086_real_primal_bound (x : Fin lpqOrder10Cert3086.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3086 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3086 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3086 lpqOrder10Cert3086_valid x h

def lpqOrder10Cert3087 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9158,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 0, 0, 6, 1, 8, 8, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 6, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3087_valid : lpqSparseCertificateCheck lpqOrder10Cert3087 = true := by
  decide +kernel

theorem lpqOrder10Cert3087_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3087 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3087_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3087.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3087 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3087 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3087 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3087 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3087 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3087 lpqOrder10Cert3087_semantic_valid) s

theorem lpqOrder10Cert3087_real_primal_bound (x : Fin lpqOrder10Cert3087.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3087 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3087 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3087 lpqOrder10Cert3087_valid x h

def lpqOrder10Cert3088 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9159,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 2, 7, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3088_valid : lpqSparseCertificateCheck lpqOrder10Cert3088 = true := by
  decide +kernel

theorem lpqOrder10Cert3088_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3088 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3088_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3088.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3088 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3088 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3088 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3088 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3088 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3088 lpqOrder10Cert3088_semantic_valid) s

theorem lpqOrder10Cert3088_real_primal_bound (x : Fin lpqOrder10Cert3088.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3088 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3088 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3088 lpqOrder10Cert3088_valid x h

def lpqOrder10Cert3089 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9163,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 1, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 6, 9, 0, 1, 1, 1, 1, 8, 6, 2, 6, 9, 0, 2, 2, 2, 2, 8, 6, 6, 3, 9, 0, 3, 3, 3, 1, 9, 9, 9, 8, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 6, 9, 0, 6, 1, 1, 1, 8, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 9, 8, 9, 0, 1, 1, 0, 9],
  demands := [(3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3089_valid : lpqSparseCertificateCheck lpqOrder10Cert3089 = true := by
  decide +kernel

theorem lpqOrder10Cert3089_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3089 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3089_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3089.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3089 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3089 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3089 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3089 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3089 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3089 lpqOrder10Cert3089_semantic_valid) s

theorem lpqOrder10Cert3089_real_primal_bound (x : Fin lpqOrder10Cert3089.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3089 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3089 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3089 lpqOrder10Cert3089_valid x h

def lpqOrder10Cert3090 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9164,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 1, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 9, 0, 2, 1, 2, 2, 8, 6, 6, 3, 7, 0, 3, 1, 3, 1, 7, 7, 9, 8, 4, 0, 1, 4, 0, 4, 5, 7, 8, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 8, 8, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 9, 9, 8, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3090_valid : lpqSparseCertificateCheck lpqOrder10Cert3090 = true := by
  decide +kernel

theorem lpqOrder10Cert3090_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3090 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3090_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3090.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3090 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3090 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3090 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3090 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3090 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3090 lpqOrder10Cert3090_semantic_valid) s

theorem lpqOrder10Cert3090_real_primal_bound (x : Fin lpqOrder10Cert3090.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3090 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3090 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3090 lpqOrder10Cert3090_valid x h

def lpqOrder10Cert3091 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9165,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 1, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 7, 6, 7, 7, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3091_valid : lpqSparseCertificateCheck lpqOrder10Cert3091 = true := by
  decide +kernel

theorem lpqOrder10Cert3091_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3091 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3091_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3091.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3091 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3091 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3091 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3091 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3091 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3091 lpqOrder10Cert3091_semantic_valid) s

theorem lpqOrder10Cert3091_real_primal_bound (x : Fin lpqOrder10Cert3091.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3091 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3091 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3091 lpqOrder10Cert3091_valid x h

def lpqOrder10Cert3092 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9168,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 3, 1, 3, 3, 3, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 1, 5, 6, 6, 7, 8, 5, 0, 0, 1, 1, 6, 6, 6, 7, 8, 0, 6, 0, 1, 1, 7, 7, 7, 7, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3092_valid : lpqSparseCertificateCheck lpqOrder10Cert3092 = true := by
  decide +kernel

theorem lpqOrder10Cert3092_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3092 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3092_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3092.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3092 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3092 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3092 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3092 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3092 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3092 lpqOrder10Cert3092_semantic_valid) s

theorem lpqOrder10Cert3092_real_primal_bound (x : Fin lpqOrder10Cert3092.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3092 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3092 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3092 lpqOrder10Cert3092_valid x h

def lpqOrder10Cert3093 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9169,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 9, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 1, 2, 1, 9, 6, 6, 3, 9, 0, 3, 1, 1, 3, 7, 7, 8, 9, 4, 0, 1, 4, 4, 4, 5, 7, 8, 9, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 8, 9, 7, 0, 1, 7, 0, 0, 8, 8, 8, 9, 8, 0, 1, 0, 8, 0, 9, 9, 8, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3093_valid : lpqSparseCertificateCheck lpqOrder10Cert3093 = true := by
  decide +kernel

theorem lpqOrder10Cert3093_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3093 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3093_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3093.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3093 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3093 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3093 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3093 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3093 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3093 lpqOrder10Cert3093_semantic_valid) s

theorem lpqOrder10Cert3093_real_primal_bound (x : Fin lpqOrder10Cert3093.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3093 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3093 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3093 lpqOrder10Cert3093_valid x h

def lpqOrder10Cert3094 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9170,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 1, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 7, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3094_valid : lpqSparseCertificateCheck lpqOrder10Cert3094 = true := by
  decide +kernel

theorem lpqOrder10Cert3094_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3094 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3094_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3094.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3094 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3094 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3094 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3094 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3094 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3094 lpqOrder10Cert3094_semantic_valid) s

theorem lpqOrder10Cert3094_real_primal_bound (x : Fin lpqOrder10Cert3094.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3094 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3094 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3094 lpqOrder10Cert3094_valid x h

def lpqOrder10Cert3095 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9173,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 2, 6, 1, 6, 7, 7, 0, 1, 1, 1, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 2, 6, 6, 6, 7, 7, 0, 6, 0, 0, 2, 7, 7, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3095_valid : lpqSparseCertificateCheck lpqOrder10Cert3095 = true := by
  decide +kernel

theorem lpqOrder10Cert3095_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3095 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3095_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3095.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3095 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3095 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3095 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3095 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3095 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3095 lpqOrder10Cert3095_semantic_valid) s

theorem lpqOrder10Cert3095_real_primal_bound (x : Fin lpqOrder10Cert3095.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3095 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3095 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3095 lpqOrder10Cert3095_valid x h

def lpqOrder10Cert3096 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9176,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 2, 6, 1, 6, 7, 7, 0, 1, 1, 1, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 1, 2, 6, 6, 6, 7, 7, 0, 6, 0, 1, 2, 7, 7, 6, 7, 7, 0, 0, 7, 1, 3, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3096_valid : lpqSparseCertificateCheck lpqOrder10Cert3096 = true := by
  decide +kernel

theorem lpqOrder10Cert3096_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3096 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3096_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3096.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3096 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3096 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3096 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3096 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3096 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3096 lpqOrder10Cert3096_semantic_valid) s

theorem lpqOrder10Cert3096_real_primal_bound (x : Fin lpqOrder10Cert3096.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3096 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3096 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3096 lpqOrder10Cert3096_valid x h

def lpqOrder10Cert3097 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9177,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 1, 0, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 1, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 6, 8, 8, 5, 0, 1, 0, 1, 6, 6, 6, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3097_valid : lpqSparseCertificateCheck lpqOrder10Cert3097 = true := by
  decide +kernel

theorem lpqOrder10Cert3097_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3097 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3097_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3097.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3097 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3097 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3097 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3097 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3097 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3097 lpqOrder10Cert3097_semantic_valid) s

theorem lpqOrder10Cert3097_real_primal_bound (x : Fin lpqOrder10Cert3097.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3097 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3097 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3097 lpqOrder10Cert3097_valid x h

def lpqOrder10Cert3098 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9180,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 1, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 7, 7, 7, 7, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3098_valid : lpqSparseCertificateCheck lpqOrder10Cert3098 = true := by
  decide +kernel

theorem lpqOrder10Cert3098_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3098 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3098_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3098.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3098 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3098 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3098 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3098 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3098 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3098 lpqOrder10Cert3098_semantic_valid) s

theorem lpqOrder10Cert3098_real_primal_bound (x : Fin lpqOrder10Cert3098.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3098 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3098 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3098 lpqOrder10Cert3098_valid x h

def lpqOrder10Cert3099 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9233,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 1, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 7, 6, 2, 7, 9, 0, 2, 2, 2, 1, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 7, 9, 6, 9, 4, 0, 1, 1, 1, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 1, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3099_valid : lpqSparseCertificateCheck lpqOrder10Cert3099 = true := by
  decide +kernel

theorem lpqOrder10Cert3099_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3099 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3099_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3099.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3099 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3099 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3099 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3099 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3099 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3099 lpqOrder10Cert3099_semantic_valid) s

theorem lpqOrder10Cert3099_real_primal_bound (x : Fin lpqOrder10Cert3099.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3099 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3099 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3099 lpqOrder10Cert3099_valid x h

def lpqOrder10Cert3100 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9234,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 1, 3, 1, 3, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 6, 8, 0, 1, 0, 1, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 2, 7, 6, 6, 3, 8, 0, 3, 1, 3, 1, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 7, 6, 8, 5, 1, 0, 1, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 6, 8, 0, 1, 7, 1, 1, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 7, 9, 9, 6, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3100_valid : lpqSparseCertificateCheck lpqOrder10Cert3100 = true := by
  decide +kernel

theorem lpqOrder10Cert3100_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3100 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3100_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3100.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3100 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3100 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3100 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3100 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3100 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3100 lpqOrder10Cert3100_semantic_valid) s

theorem lpqOrder10Cert3100_real_primal_bound (x : Fin lpqOrder10Cert3100.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3100 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3100 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3100 lpqOrder10Cert3100_valid x h

def lpqOrder10Cert3101 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9235,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 1, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 6, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3101_valid : lpqSparseCertificateCheck lpqOrder10Cert3101 = true := by
  decide +kernel

theorem lpqOrder10Cert3101_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3101 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3101_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3101.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3101 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3101 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3101 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3101 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3101 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3101 lpqOrder10Cert3101_semantic_valid) s

theorem lpqOrder10Cert3101_real_primal_bound (x : Fin lpqOrder10Cert3101.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3101 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3101 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3101 lpqOrder10Cert3101_valid x h

def lpqOrder10Cert3102 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9239,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 3, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 8, 8, 7, 9, 1, 0, 1, 0, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 0, 9, 6, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3102_valid : lpqSparseCertificateCheck lpqOrder10Cert3102 = true := by
  decide +kernel

theorem lpqOrder10Cert3102_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3102 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3102_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3102.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3102 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3102 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3102 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3102 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3102 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3102 lpqOrder10Cert3102_semantic_valid) s

theorem lpqOrder10Cert3102_real_primal_bound (x : Fin lpqOrder10Cert3102.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3102 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3102 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3102 lpqOrder10Cert3102_valid x h

def lpqOrder10Cert3103 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9240,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 5, 3, 3, 1, 3, 4, 3, 3, 3, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 0, 5, 5, 1, 7, 7, 9, 1, 0, 1, 1, 5, 6, 7, 2, 7, 9, 0, 2, 2, 2, 6, 5, 7, 7, 3, 9, 1, 2, 3, 1, 5, 5, 5, 6, 7, 4, 9, 9, 1, 0, 4, 5, 5, 6, 7, 9, 5, 0, 1, 0, 5, 6, 5, 6, 7, 9, 0, 6, 2, 0, 6, 5, 7, 7, 7, 9, 1, 2, 7, 1, 5, 8, 8, 8, 7, 9, 0, 0, 1, 8, 5, 5, 5, 6, 7, 9, 9, 9, 1, 0, 9],
  demands := [(0, 3), (3, 9), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3103_valid : lpqSparseCertificateCheck lpqOrder10Cert3103 = true := by
  decide +kernel

theorem lpqOrder10Cert3103_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3103 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3103_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3103.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3103 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3103 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3103 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3103 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3103 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3103 lpqOrder10Cert3103_semantic_valid) s

theorem lpqOrder10Cert3103_real_primal_bound (x : Fin lpqOrder10Cert3103.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3103 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3103 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3103 lpqOrder10Cert3103_valid x h

def lpqOrder10Cert3104 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9241,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 4, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 1, 7, 1, 6, 6, 9, 0, 1, 1, 1, 1, 7, 6, 2, 6, 9, 0, 2, 2, 2, 1, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 7, 9, 6, 9, 4, 0, 1, 1, 1, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 1, 7, 6, 6, 6, 9, 0, 6, 1, 1, 1, 7, 7, 7, 8, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3104_valid : lpqSparseCertificateCheck lpqOrder10Cert3104 = true := by
  decide +kernel

theorem lpqOrder10Cert3104_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3104 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3104_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3104.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3104 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3104 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3104 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3104 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3104 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3104 lpqOrder10Cert3104_semantic_valid) s

theorem lpqOrder10Cert3104_real_primal_bound (x : Fin lpqOrder10Cert3104.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3104 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3104 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3104 lpqOrder10Cert3104_valid x h

def lpqOrder10Cert3105 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9242,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 6, 6, 8, 0, 1, 1, 1, 2, 7, 6, 2, 6, 9, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 6, 6, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 7, 6, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3105_valid : lpqSparseCertificateCheck lpqOrder10Cert3105 = true := by
  decide +kernel

theorem lpqOrder10Cert3105_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3105 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3105_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3105.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3105 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3105 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3105 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3105 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3105 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3105 lpqOrder10Cert3105_semantic_valid) s

theorem lpqOrder10Cert3105_real_primal_bound (x : Fin lpqOrder10Cert3105.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3105 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3105 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3105 lpqOrder10Cert3105_valid x h

def lpqOrder10Cert3106 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9243,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 1, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3106_valid : lpqSparseCertificateCheck lpqOrder10Cert3106 = true := by
  decide +kernel

theorem lpqOrder10Cert3106_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3106 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3106_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3106.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3106 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3106 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3106 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3106 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3106 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3106 lpqOrder10Cert3106_semantic_valid) s

theorem lpqOrder10Cert3106_real_primal_bound (x : Fin lpqOrder10Cert3106.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3106 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3106 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3106 lpqOrder10Cert3106_valid x h

def lpqOrder10Cert3107 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9248,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 8, 8, 7, 9, 1, 0, 1, 0, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 0, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3107_valid : lpqSparseCertificateCheck lpqOrder10Cert3107 = true := by
  decide +kernel

theorem lpqOrder10Cert3107_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3107 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3107_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3107.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3107 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3107 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3107 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3107 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3107 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3107 lpqOrder10Cert3107_semantic_valid) s

theorem lpqOrder10Cert3107_real_primal_bound (x : Fin lpqOrder10Cert3107.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3107 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3107 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3107 lpqOrder10Cert3107_valid x h

def lpqOrder10Cert3108 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9249,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 1, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 1, 7, 1, 6, 6, 9, 0, 1, 1, 1, 1, 7, 6, 2, 6, 9, 0, 2, 2, 2, 2, 7, 6, 6, 3, 9, 0, 3, 3, 3, 1, 7, 9, 9, 6, 4, 0, 1, 1, 1, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 1, 7, 6, 6, 6, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 7, 9, 9, 6, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (3, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3108_valid : lpqSparseCertificateCheck lpqOrder10Cert3108 = true := by
  decide +kernel

theorem lpqOrder10Cert3108_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3108 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3108_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3108.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3108 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3108 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3108 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3108 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3108 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3108 lpqOrder10Cert3108_semantic_valid) s

theorem lpqOrder10Cert3108_real_primal_bound (x : Fin lpqOrder10Cert3108.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3108 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3108 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3108 lpqOrder10Cert3108_valid x h

def lpqOrder10Cert3109 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9250,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 1, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 7, 0, 3, 1, 3, 1, 9, 7, 7, 6, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 9, 8, 9, 0, 1, 1, 0, 9],
  demands := [(3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3109_valid : lpqSparseCertificateCheck lpqOrder10Cert3109 = true := by
  decide +kernel

theorem lpqOrder10Cert3109_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3109 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3109_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3109.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3109 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3109 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3109 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3109 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3109 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3109 lpqOrder10Cert3109_semantic_valid) s

theorem lpqOrder10Cert3109_real_primal_bound (x : Fin lpqOrder10Cert3109.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3109 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3109 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3109 lpqOrder10Cert3109_valid x h

def lpqOrder10Cert3110 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9251,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 7, 0, 1, 1, 0, 1, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 2, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 8, 7, 7, 9, 4, 0, 1, 4, 1, 4, 5, 8, 8, 8, 7, 5, 1, 1, 0, 1, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 7, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3110_valid : lpqSparseCertificateCheck lpqOrder10Cert3110 = true := by
  decide +kernel

theorem lpqOrder10Cert3110_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3110 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3110_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3110.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3110 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3110 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3110 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3110 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3110 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3110 lpqOrder10Cert3110_semantic_valid) s

theorem lpqOrder10Cert3110_real_primal_bound (x : Fin lpqOrder10Cert3110.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3110 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3110 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3110 lpqOrder10Cert3110_valid x h

def lpqOrder10Cert3111 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9252,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 2, 7, 6, 6, 3, 8, 0, 3, 3, 3, 1, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 6, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3111_valid : lpqSparseCertificateCheck lpqOrder10Cert3111 = true := by
  decide +kernel

theorem lpqOrder10Cert3111_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3111 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3111_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3111.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3111 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3111 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3111 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3111 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3111 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3111 lpqOrder10Cert3111_semantic_valid) s

theorem lpqOrder10Cert3111_real_primal_bound (x : Fin lpqOrder10Cert3111.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3111 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3111 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3111 lpqOrder10Cert3111_valid x h

def lpqOrder10Cert3112 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9255,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 5, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 3, 4, 0, 3, 8, 1, 6, 6, 7, 0, 1, 1, 3, 1, 8, 6, 2, 6, 7, 0, 2, 2, 3, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 1, 5, 6, 6, 8, 8, 5, 3, 4, 0, 3, 8, 6, 6, 6, 7, 0, 6, 1, 3, 1, 8, 7, 7, 6, 7, 0, 1, 7, 4, 1, 8, 6, 6, 8, 8, 0, 3, 4, 8, 3, 8, 9, 9, 9, 7, 0, 1, 1, 3, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3112_valid : lpqSparseCertificateCheck lpqOrder10Cert3112 = true := by
  decide +kernel

theorem lpqOrder10Cert3112_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3112 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3112_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3112.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3112 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3112 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3112 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3112 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3112 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3112 lpqOrder10Cert3112_semantic_valid) s

theorem lpqOrder10Cert3112_real_primal_bound (x : Fin lpqOrder10Cert3112.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3112 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3112 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3112 lpqOrder10Cert3112_valid x h

def lpqOrder10Cert3113 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9256,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 7, 0, 1, 0, 0, 4, 7, 1, 6, 6, 7, 0, 1, 1, 1, 2, 8, 6, 2, 6, 9, 0, 2, 1, 2, 2, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 7, 7, 9, 9, 4, 0, 1, 4, 0, 4, 5, 7, 8, 8, 7, 5, 1, 0, 0, 4, 7, 6, 6, 6, 7, 0, 6, 1, 1, 2, 7, 7, 8, 8, 7, 0, 1, 7, 0, 4, 8, 8, 8, 8, 7, 0, 1, 0, 8, 2, 8, 6, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3113_valid : lpqSparseCertificateCheck lpqOrder10Cert3113 = true := by
  decide +kernel

theorem lpqOrder10Cert3113_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3113 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3113_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3113.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3113 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3113 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3113 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3113 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3113 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3113 lpqOrder10Cert3113_semantic_valid) s

theorem lpqOrder10Cert3113_real_primal_bound (x : Fin lpqOrder10Cert3113.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3113 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3113 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3113 lpqOrder10Cert3113_valid x h

def lpqOrder10Cert3114 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9257,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 5, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 6, 7, 0, 1, 0, 0, 4, 7, 1, 6, 6, 7, 0, 1, 1, 1, 2, 8, 6, 2, 6, 8, 0, 2, 1, 2, 2, 7, 6, 6, 3, 9, 0, 3, 1, 1, 3, 7, 7, 8, 9, 4, 0, 1, 4, 4, 4, 5, 7, 8, 6, 7, 5, 1, 0, 0, 4, 7, 6, 6, 6, 7, 0, 6, 1, 1, 2, 7, 7, 8, 6, 7, 0, 1, 7, 0, 4, 8, 8, 8, 6, 8, 0, 1, 0, 8, 2, 8, 6, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(0, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3114_valid : lpqSparseCertificateCheck lpqOrder10Cert3114 = true := by
  decide +kernel

theorem lpqOrder10Cert3114_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3114 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3114_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3114.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3114 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3114 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3114 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3114 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3114 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3114 lpqOrder10Cert3114_semantic_valid) s

theorem lpqOrder10Cert3114_real_primal_bound (x : Fin lpqOrder10Cert3114.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3114 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3114 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3114 lpqOrder10Cert3114_valid x h

def lpqOrder10Cert3115 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9258,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 3, 1, 1, 4, 2, 2, 0, 2, 5, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 5, 3, 0, 4, 2, 4, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 6, 7, 0, 1, 0, 1, 4, 7, 1, 6, 6, 7, 0, 1, 1, 1, 2, 7, 6, 2, 6, 8, 0, 2, 1, 2, 2, 7, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 7, 8, 8, 4, 0, 1, 4, 4, 4, 5, 7, 6, 6, 7, 5, 1, 0, 1, 4, 7, 6, 6, 6, 7, 0, 6, 1, 1, 2, 7, 7, 6, 6, 7, 0, 1, 7, 1, 4, 7, 8, 8, 8, 8, 0, 1, 1, 8, 2, 7, 6, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(0, 2), (0, 3), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3115_valid : lpqSparseCertificateCheck lpqOrder10Cert3115 = true := by
  decide +kernel

theorem lpqOrder10Cert3115_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3115 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3115_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3115.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3115 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3115 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3115 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3115 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3115 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3115 lpqOrder10Cert3115_semantic_valid) s

theorem lpqOrder10Cert3115_real_primal_bound (x : Fin lpqOrder10Cert3115.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3115 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3115 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3115 lpqOrder10Cert3115_valid x h

def lpqOrder10Cert3116 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9259,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 7, 0, 1, 0, 0, 4, 7, 1, 6, 6, 7, 0, 1, 1, 1, 2, 8, 6, 2, 6, 8, 0, 2, 1, 2, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 7, 8, 8, 4, 0, 1, 4, 4, 4, 5, 7, 8, 8, 7, 5, 1, 0, 0, 4, 7, 6, 6, 6, 7, 0, 6, 1, 1, 2, 7, 7, 8, 8, 7, 0, 1, 7, 0, 4, 8, 8, 8, 8, 8, 0, 1, 0, 8, 2, 8, 6, 9, 9, 9, 0, 2, 4, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3116_valid : lpqSparseCertificateCheck lpqOrder10Cert3116 = true := by
  decide +kernel

theorem lpqOrder10Cert3116_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3116 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3116_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3116.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3116 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3116 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3116 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3116 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3116 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3116 lpqOrder10Cert3116_semantic_valid) s

theorem lpqOrder10Cert3116_real_primal_bound (x : Fin lpqOrder10Cert3116.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3116 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3116 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3116 lpqOrder10Cert3116_valid x h

def lpqOrder10Cert3117 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9264,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 8, 7, 7, 8, 1, 0, 1, 0, 7, 8, 2, 7, 7, 8, 0, 2, 2, 0, 7, 6, 7, 3, 7, 9, 0, 3, 0, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 7, 7, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3117_valid : lpqSparseCertificateCheck lpqOrder10Cert3117 = true := by
  decide +kernel

theorem lpqOrder10Cert3117_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3117 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3117_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3117.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3117 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3117 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3117 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3117 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3117 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3117 lpqOrder10Cert3117_semantic_valid) s

theorem lpqOrder10Cert3117_real_primal_bound (x : Fin lpqOrder10Cert3117.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3117 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3117 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3117 lpqOrder10Cert3117_valid x h

def lpqOrder10Cert3118 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9266,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 6, 7, 0, 1, 1, 1, 2, 8, 6, 2, 6, 7, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 6, 7, 0, 6, 1, 1, 2, 8, 7, 7, 6, 7, 0, 1, 7, 1, 2, 8, 8, 6, 8, 8, 0, 1, 1, 8, 3, 8, 6, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3118_valid : lpqSparseCertificateCheck lpqOrder10Cert3118 = true := by
  decide +kernel

theorem lpqOrder10Cert3118_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3118 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3118_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3118.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3118 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3118 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3118 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3118 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3118 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3118 lpqOrder10Cert3118_semantic_valid) s

theorem lpqOrder10Cert3118_real_primal_bound (x : Fin lpqOrder10Cert3118.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3118 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3118 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3118 lpqOrder10Cert3118_valid x h

def lpqOrder10Cert3119 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9268,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 2, 2, 1, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 8, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 6, 7, 0, 6, 1, 1, 1, 8, 7, 7, 6, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3119_valid : lpqSparseCertificateCheck lpqOrder10Cert3119 = true := by
  decide +kernel

theorem lpqOrder10Cert3119_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3119 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3119_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3119.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3119 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3119 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3119 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3119 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3119 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3119 lpqOrder10Cert3119_semantic_valid) s

theorem lpqOrder10Cert3119_real_primal_bound (x : Fin lpqOrder10Cert3119.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3119 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3119 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3119 lpqOrder10Cert3119_valid x h

end Erdos23
