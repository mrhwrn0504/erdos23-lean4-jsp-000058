module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2976 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8530,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 0, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 2, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2976_valid : lpqSparseCertificateCheck lpqOrder10Cert2976 = true := by
  decide +kernel

theorem lpqOrder10Cert2976_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2976 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2976_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2976.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2976 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2976 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2976 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2976 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2976 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2976 lpqOrder10Cert2976_semantic_valid) s

theorem lpqOrder10Cert2976_real_primal_bound (x : Fin lpqOrder10Cert2976.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2976 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2976 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2976 lpqOrder10Cert2976_valid x h

def lpqOrder10Cert2977 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8531,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 3, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 6, 8, 9, 8, 5, 0, 1, 0, 0, 6, 6, 8, 9, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 6, 8, 9, 9, 0, 0, 3, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2977_valid : lpqSparseCertificateCheck lpqOrder10Cert2977 = true := by
  decide +kernel

theorem lpqOrder10Cert2977_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2977 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2977_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2977.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2977 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2977 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2977 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2977 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2977 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2977 lpqOrder10Cert2977_semantic_valid) s

theorem lpqOrder10Cert2977_real_primal_bound (x : Fin lpqOrder10Cert2977.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2977 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2977 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2977 lpqOrder10Cert2977_valid x h

def lpqOrder10Cert2978 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8532,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 6, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2978_valid : lpqSparseCertificateCheck lpqOrder10Cert2978 = true := by
  decide +kernel

theorem lpqOrder10Cert2978_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2978 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2978_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2978.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2978 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2978 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2978 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2978 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2978 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2978 lpqOrder10Cert2978_semantic_valid) s

theorem lpqOrder10Cert2978_real_primal_bound (x : Fin lpqOrder10Cert2978.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2978 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2978 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2978 lpqOrder10Cert2978_valid x h

def lpqOrder10Cert2979 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8533,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 9, 8, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2979_valid : lpqSparseCertificateCheck lpqOrder10Cert2979 = true := by
  decide +kernel

theorem lpqOrder10Cert2979_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2979 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2979_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2979.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2979 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2979 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2979 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2979 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2979 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2979 lpqOrder10Cert2979_semantic_valid) s

theorem lpqOrder10Cert2979_real_primal_bound (x : Fin lpqOrder10Cert2979.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2979 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2979 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2979 lpqOrder10Cert2979_valid x h

def lpqOrder10Cert2980 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8537,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 1, 3, 1, 3, 3, 3, 5, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 7, 0, 0, 1, 1, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 0, 9, 7, 2, 7, 7, 0, 1, 2, 2, 2, 9, 7, 7, 3, 7, 0, 1, 3, 3, 3, 6, 7, 7, 7, 4, 0, 1, 4, 4, 2, 5, 6, 9, 9, 7, 5, 0, 1, 1, 0, 6, 6, 9, 9, 7, 0, 6, 1, 1, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 2, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 6, 9, 9, 7, 0, 0, 2, 2, 9],
  demands := [(0, 4), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2980_valid : lpqSparseCertificateCheck lpqOrder10Cert2980 = true := by
  decide +kernel

theorem lpqOrder10Cert2980_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2980 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2980_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2980.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2980 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2980 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2980 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2980 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2980 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2980 lpqOrder10Cert2980_semantic_valid) s

theorem lpqOrder10Cert2980_real_primal_bound (x : Fin lpqOrder10Cert2980.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2980 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2980 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2980 lpqOrder10Cert2980_valid x h

def lpqOrder10Cert2981 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8541,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 1, 0, 6, 1, 8, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 0, 5, 6, 7, 7, 7, 5, 0, 0, 1, 0, 6, 6, 7, 7, 7, 0, 6, 0, 1, 0, 7, 6, 7, 7, 7, 0, 0, 7, 2, 0, 6, 8, 8, 8, 8, 0, 1, 2, 8, 2, 9, 6, 9, 9, 7, 0, 0, 0, 2, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2981_valid : lpqSparseCertificateCheck lpqOrder10Cert2981 = true := by
  decide +kernel

theorem lpqOrder10Cert2981_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2981 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2981_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2981.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2981 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2981 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2981 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2981 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2981 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2981 lpqOrder10Cert2981_semantic_valid) s

theorem lpqOrder10Cert2981_real_primal_bound (x : Fin lpqOrder10Cert2981.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2981 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2981 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2981 lpqOrder10Cert2981_valid x h

def lpqOrder10Cert2982 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8542,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 3, 1, 3, 3, 3, 5, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 0, 1, 0, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 0, 8, 7, 2, 7, 7, 0, 1, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 6, 7, 7, 7, 4, 0, 1, 4, 1, 2, 5, 6, 8, 8, 7, 5, 0, 1, 0, 0, 6, 6, 8, 8, 7, 0, 6, 1, 0, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 2, 8, 8, 8, 8, 7, 0, 0, 1, 8, 0, 9, 6, 9, 9, 7, 0, 0, 2, 0, 9],
  demands := [(0, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2982_valid : lpqSparseCertificateCheck lpqOrder10Cert2982 = true := by
  decide +kernel

theorem lpqOrder10Cert2982_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2982 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2982_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2982.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2982 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2982 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2982 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2982 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2982 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2982 lpqOrder10Cert2982_semantic_valid) s

theorem lpqOrder10Cert2982_real_primal_bound (x : Fin lpqOrder10Cert2982.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2982 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2982 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2982 lpqOrder10Cert2982_valid x h

def lpqOrder10Cert2983 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8543,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 0, 8, 7, 2, 7, 7, 0, 1, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 2, 9, 7, 7, 7, 4, 0, 1, 4, 1, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 2, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 6, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2983_valid : lpqSparseCertificateCheck lpqOrder10Cert2983 = true := by
  decide +kernel

theorem lpqOrder10Cert2983_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2983 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2983_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2983.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2983 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2983 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2983 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2983 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2983 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2983 lpqOrder10Cert2983_semantic_valid) s

theorem lpqOrder10Cert2983_real_primal_bound (x : Fin lpqOrder10Cert2983.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2983 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2983 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2983 lpqOrder10Cert2983_valid x h

def lpqOrder10Cert2984 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8544,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 0, 8, 7, 2, 7, 7, 0, 1, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 2, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 2, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 6, 9, 9, 8, 0, 0, 2, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2984_valid : lpqSparseCertificateCheck lpqOrder10Cert2984 = true := by
  decide +kernel

theorem lpqOrder10Cert2984_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2984 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2984_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2984.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2984 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2984 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2984 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2984 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2984 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2984 lpqOrder10Cert2984_semantic_valid) s

theorem lpqOrder10Cert2984_real_primal_bound (x : Fin lpqOrder10Cert2984.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2984 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2984 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2984 lpqOrder10Cert2984_valid x h

def lpqOrder10Cert2985 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8576,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 0, 2, 2, 0, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 0, 0, 6, 6, 7, 8, 8, 0, 6, 0, 0, 0, 7, 7, 7, 8, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 7, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2985_valid : lpqSparseCertificateCheck lpqOrder10Cert2985 = true := by
  decide +kernel

theorem lpqOrder10Cert2985_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2985 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2985_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2985.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2985 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2985 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2985 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2985 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2985 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2985 lpqOrder10Cert2985_semantic_valid) s

theorem lpqOrder10Cert2985_real_primal_bound (x : Fin lpqOrder10Cert2985.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2985 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2985 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2985 lpqOrder10Cert2985_valid x h

def lpqOrder10Cert2986 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8582,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 0, 0, 6, 1, 8, 8, 8, 0, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 0, 5, 6, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 6, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2986_valid : lpqSparseCertificateCheck lpqOrder10Cert2986 = true := by
  decide +kernel

theorem lpqOrder10Cert2986_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2986 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2986_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2986.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2986 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2986 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2986 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2986 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2986 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2986 lpqOrder10Cert2986_semantic_valid) s

theorem lpqOrder10Cert2986_real_primal_bound (x : Fin lpqOrder10Cert2986.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2986 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2986 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2986 lpqOrder10Cert2986_valid x h

def lpqOrder10Cert2987 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8585,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 0, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 0, 5, 6, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 8, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2987_valid : lpqSparseCertificateCheck lpqOrder10Cert2987 = true := by
  decide +kernel

theorem lpqOrder10Cert2987_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2987 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2987_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2987.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2987 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2987 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2987 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2987 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2987 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2987 lpqOrder10Cert2987_semantic_valid) s

theorem lpqOrder10Cert2987_real_primal_bound (x : Fin lpqOrder10Cert2987.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2987 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2987 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2987 lpqOrder10Cert2987_valid x h

def lpqOrder10Cert2988 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8588,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 0, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2988_valid : lpqSparseCertificateCheck lpqOrder10Cert2988 = true := by
  decide +kernel

theorem lpqOrder10Cert2988_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2988 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2988_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2988.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2988 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2988 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2988 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2988 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2988 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2988 lpqOrder10Cert2988_semantic_valid) s

theorem lpqOrder10Cert2988_real_primal_bound (x : Fin lpqOrder10Cert2988.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2988 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2988 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2988 lpqOrder10Cert2988_valid x h

def lpqOrder10Cert2989 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8598,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 4, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 1, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 4, 2, 2, 1, 1, 3, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 7, 7, 9, 9, 0, 1, 0, 3, 5, 7, 1, 6, 8, 8, 0, 1, 1, 6, 7, 7, 6, 2, 8, 8, 0, 2, 2, 6, 7, 5, 6, 6, 3, 8, 9, 8, 9, 3, 3, 5, 6, 6, 8, 4, 9, 8, 9, 4, 4, 5, 7, 7, 9, 9, 5, 1, 0, 3, 5, 7, 6, 6, 8, 8, 0, 6, 1, 6, 7, 7, 7, 7, 9, 9, 0, 1, 7, 6, 7, 5, 6, 6, 8, 8, 9, 8, 9, 8, 3, 5, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(0, 8), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2989_valid : lpqSparseCertificateCheck lpqOrder10Cert2989 = true := by
  decide +kernel

theorem lpqOrder10Cert2989_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2989 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2989_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2989.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2989 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2989 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2989 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2989 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2989 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2989 lpqOrder10Cert2989_semantic_valid) s

theorem lpqOrder10Cert2989_real_primal_bound (x : Fin lpqOrder10Cert2989.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2989 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2989 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2989 lpqOrder10Cert2989_valid x h

def lpqOrder10Cert2990 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8599,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 8, 8, 0, 1, 1, 1, 1, 8, 6, 2, 9, 9, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 1, 3, 3, 8, 8, 9, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 8, 8, 0, 6, 1, 1, 1, 8, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2990_valid : lpqSparseCertificateCheck lpqOrder10Cert2990 = true := by
  decide +kernel

theorem lpqOrder10Cert2990_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2990 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2990_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2990.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2990 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2990 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2990 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2990 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2990 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2990 lpqOrder10Cert2990_semantic_valid) s

theorem lpqOrder10Cert2990_real_primal_bound (x : Fin lpqOrder10Cert2990.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2990 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2990 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2990 lpqOrder10Cert2990_valid x h

def lpqOrder10Cert2991 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8600,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 6, 7, 2, 9, 9, 0, 1, 2, 1, 2, 8, 8, 9, 3, 8, 0, 0, 1, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 0, 1, 6, 6, 7, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 7, 8, 8, 0, 0, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2991_valid : lpqSparseCertificateCheck lpqOrder10Cert2991 = true := by
  decide +kernel

theorem lpqOrder10Cert2991_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2991 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2991_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2991.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2991 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2991 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2991 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2991 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2991 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2991 lpqOrder10Cert2991_semantic_valid) s

theorem lpqOrder10Cert2991_real_primal_bound (x : Fin lpqOrder10Cert2991.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2991 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2991 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2991 lpqOrder10Cert2991_valid x h

def lpqOrder10Cert2992 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8601,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 4, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 4, 2, 2, 1, 1, 3, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 9, 9, 0, 9, 0, 3, 5, 7, 1, 6, 8, 8, 9, 1, 1, 6, 6, 7, 6, 2, 8, 8, 9, 2, 2, 6, 6, 5, 6, 6, 3, 8, 9, 8, 9, 3, 3, 5, 6, 6, 8, 4, 9, 8, 9, 4, 4, 5, 7, 7, 9, 9, 5, 9, 0, 3, 5, 7, 6, 6, 8, 8, 9, 6, 1, 6, 6, 7, 7, 7, 9, 9, 0, 1, 7, 6, 7, 5, 6, 6, 8, 8, 9, 8, 9, 8, 3, 5, 6, 6, 9, 9, 9, 9, 9, 3, 9],
  demands := [(0, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2992_valid : lpqSparseCertificateCheck lpqOrder10Cert2992 = true := by
  decide +kernel

theorem lpqOrder10Cert2992_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2992 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2992_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2992.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2992 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2992 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2992 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2992 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2992 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2992 lpqOrder10Cert2992_semantic_valid) s

theorem lpqOrder10Cert2992_real_primal_bound (x : Fin lpqOrder10Cert2992.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2992 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2992 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2992 lpqOrder10Cert2992_valid x h

def lpqOrder10Cert2993 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8640,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 7, 7, 1, 6, 8, 8, 8, 1, 1, 6, 6, 7, 6, 2, 8, 8, 8, 2, 2, 6, 6, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 7, 7, 6, 6, 8, 8, 8, 6, 1, 6, 6, 7, 7, 7, 8, 8, 0, 1, 7, 7, 7, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 7, 6, 6, 9, 9, 8, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2993_valid : lpqSparseCertificateCheck lpqOrder10Cert2993 = true := by
  decide +kernel

theorem lpqOrder10Cert2993_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2993 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2993_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2993.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2993 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2993 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2993 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2993 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2993 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2993 lpqOrder10Cert2993_semantic_valid) s

theorem lpqOrder10Cert2993_real_primal_bound (x : Fin lpqOrder10Cert2993.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2993 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2993 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2993 lpqOrder10Cert2993_valid x h

def lpqOrder10Cert2994 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8672,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 6, 8, 8, 8, 1, 1, 6, 6, 7, 6, 2, 8, 8, 8, 2, 2, 6, 6, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 6, 8, 8, 8, 6, 1, 6, 6, 7, 7, 7, 8, 8, 0, 1, 7, 7, 7, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 5, 6, 6, 9, 9, 9, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2994_valid : lpqSparseCertificateCheck lpqOrder10Cert2994 = true := by
  decide +kernel

theorem lpqOrder10Cert2994_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2994 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2994_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2994.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2994 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2994 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2994 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2994 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2994 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2994 lpqOrder10Cert2994_semantic_valid) s

theorem lpqOrder10Cert2994_real_primal_bound (x : Fin lpqOrder10Cert2994.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2994 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2994 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2994 lpqOrder10Cert2994_valid x h

def lpqOrder10Cert2995 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8675,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 7, 7, 9, 0, 1, 1, 1, 0, 7, 7, 2, 7, 9, 0, 1, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 7, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 7, 7, 9, 0, 6, 1, 1, 0, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2995_valid : lpqSparseCertificateCheck lpqOrder10Cert2995 = true := by
  decide +kernel

theorem lpqOrder10Cert2995_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2995 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2995_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2995.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2995 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2995 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2995 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2995 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2995 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2995 lpqOrder10Cert2995_semantic_valid) s

theorem lpqOrder10Cert2995_real_primal_bound (x : Fin lpqOrder10Cert2995.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2995 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2995 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2995 lpqOrder10Cert2995_valid x h

def lpqOrder10Cert2996 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8676,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 7, 9, 0, 1, 1, 1, 0, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 6, 9, 9, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 7, 9, 0, 1, 7, 1, 2, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2996_valid : lpqSparseCertificateCheck lpqOrder10Cert2996 = true := by
  decide +kernel

theorem lpqOrder10Cert2996_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2996 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2996_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2996.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2996 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2996 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2996 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2996 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2996 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2996 lpqOrder10Cert2996_semantic_valid) s

theorem lpqOrder10Cert2996_real_primal_bound (x : Fin lpqOrder10Cert2996.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2996 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2996 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2996 lpqOrder10Cert2996_valid x h

def lpqOrder10Cert2997 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8677,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 1, 3, 3, 1, 3, 3, 3, 5, 0, 2, 4, 2, 2, 1, 1, 3, 3, 5, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 0, 2, 0, 0, 6, 1, 8, 8, 7, 0, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 8, 8, 7, 7, 4, 0, 0, 4, 2, 2, 5, 6, 8, 8, 7, 5, 0, 2, 0, 0, 6, 6, 8, 8, 7, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 7, 0, 0, 2, 8, 0, 9, 9, 9, 9, 7, 0, 0, 2, 0, 9],
  demands := [(0, 4), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2997_valid : lpqSparseCertificateCheck lpqOrder10Cert2997 = true := by
  decide +kernel

theorem lpqOrder10Cert2997_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2997 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2997_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2997.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2997 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2997 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2997 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2997 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2997 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2997 lpqOrder10Cert2997_semantic_valid) s

theorem lpqOrder10Cert2997_real_primal_bound (x : Fin lpqOrder10Cert2997.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2997 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2997 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2997 lpqOrder10Cert2997_valid x h

def lpqOrder10Cert2998 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8678,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 0, 1, 6, 1, 6, 8, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 1, 5, 6, 6, 8, 8, 5, 0, 0, 0, 1, 6, 6, 6, 8, 8, 0, 6, 0, 0, 1, 7, 7, 7, 8, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2998_valid : lpqSparseCertificateCheck lpqOrder10Cert2998 = true := by
  decide +kernel

theorem lpqOrder10Cert2998_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2998 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2998_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2998.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2998 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2998 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2998 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2998 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2998 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2998 lpqOrder10Cert2998_semantic_valid) s

theorem lpqOrder10Cert2998_real_primal_bound (x : Fin lpqOrder10Cert2998.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2998 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2998 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2998 lpqOrder10Cert2998_valid x h

def lpqOrder10Cert2999 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8684,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 1, 6, 1, 7, 7, 9, 0, 1, 1, 1, 1, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 3, 3, 6, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 1, 6, 6, 8, 8, 9, 0, 6, 1, 0, 1, 6, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2999_valid : lpqSparseCertificateCheck lpqOrder10Cert2999 = true := by
  decide +kernel

theorem lpqOrder10Cert2999_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2999 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2999_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2999.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2999 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2999 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2999 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2999 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2999 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2999 lpqOrder10Cert2999_semantic_valid) s

theorem lpqOrder10Cert2999_real_primal_bound (x : Fin lpqOrder10Cert2999.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2999 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2999 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2999 lpqOrder10Cert2999_valid x h

def lpqOrder10Cert3000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8685,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 4, 3, 1, 3, 1, 3, 2, 2, 4, 4, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 8, 6, 2, 6, 7, 0, 2, 1, 2, 1, 8, 6, 6, 3, 7, 0, 3, 1, 3, 1, 7, 7, 8, 8, 4, 0, 1, 4, 0, 4, 5, 7, 8, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 8, 8, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 9, 8, 8, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (3, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3000_valid : lpqSparseCertificateCheck lpqOrder10Cert3000 = true := by
  decide +kernel

theorem lpqOrder10Cert3000_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3000 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3000_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3000.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3000 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3000 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3000 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3000 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3000 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3000 lpqOrder10Cert3000_semantic_valid) s

theorem lpqOrder10Cert3000_real_primal_bound (x : Fin lpqOrder10Cert3000.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3000 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3000 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3000 lpqOrder10Cert3000_valid x h

def lpqOrder10Cert3001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8686,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 2, 1, 8, 6, 2, 6, 8, 0, 2, 1, 2, 1, 8, 6, 6, 3, 8, 0, 3, 1, 3, 1, 7, 7, 8, 8, 4, 0, 1, 4, 4, 4, 5, 7, 8, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 2, 1, 7, 7, 8, 8, 7, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 8, 8, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3001_valid : lpqSparseCertificateCheck lpqOrder10Cert3001 = true := by
  decide +kernel

theorem lpqOrder10Cert3001_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3001 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3001_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3001.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3001 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3001 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3001 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3001 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3001 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3001 lpqOrder10Cert3001_semantic_valid) s

theorem lpqOrder10Cert3001_real_primal_bound (x : Fin lpqOrder10Cert3001.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3001 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3001 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3001 lpqOrder10Cert3001_valid x h

def lpqOrder10Cert3002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8687,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 0, 1, 6, 1, 6, 8, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 2, 2, 1, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 0, 1, 6, 6, 6, 8, 8, 0, 6, 0, 0, 1, 7, 7, 7, 8, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3002_valid : lpqSparseCertificateCheck lpqOrder10Cert3002 = true := by
  decide +kernel

theorem lpqOrder10Cert3002_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3002 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3002_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3002.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3002 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3002 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3002 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3002 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3002 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3002 lpqOrder10Cert3002_semantic_valid) s

theorem lpqOrder10Cert3002_real_primal_bound (x : Fin lpqOrder10Cert3002.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3002 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3002 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3002 lpqOrder10Cert3002_valid x h

def lpqOrder10Cert3003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8693,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 7, 7, 9, 9, 1, 1, 1, 0, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 0, 9, 6, 9, 7, 4, 9, 0, 0, 0, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3003_valid : lpqSparseCertificateCheck lpqOrder10Cert3003 = true := by
  decide +kernel

theorem lpqOrder10Cert3003_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3003 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3003_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3003.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3003 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3003 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3003 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3003 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3003 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3003 lpqOrder10Cert3003_semantic_valid) s

theorem lpqOrder10Cert3003_real_primal_bound (x : Fin lpqOrder10Cert3003.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3003 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3003 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3003 lpqOrder10Cert3003_valid x h

def lpqOrder10Cert3004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8694,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 3, 1, 3, 3, 3, 5, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 0, 1, 0, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 1, 8, 7, 2, 7, 7, 0, 1, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 6, 7, 7, 7, 4, 0, 1, 4, 1, 1, 5, 6, 8, 8, 7, 5, 0, 1, 0, 0, 6, 6, 8, 8, 7, 0, 6, 1, 0, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 7, 0, 0, 1, 8, 0, 9, 9, 9, 9, 7, 0, 0, 1, 0, 9],
  demands := [(0, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3004_valid : lpqSparseCertificateCheck lpqOrder10Cert3004 = true := by
  decide +kernel

theorem lpqOrder10Cert3004_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3004 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3004_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3004.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3004 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3004 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3004 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3004 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3004 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3004 lpqOrder10Cert3004_semantic_valid) s

theorem lpqOrder10Cert3004_real_primal_bound (x : Fin lpqOrder10Cert3004.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3004 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3004 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3004 lpqOrder10Cert3004_valid x h

def lpqOrder10Cert3005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8695,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 9, 0, 0, 0, 1, 0, 6, 1, 6, 8, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 2, 2, 2, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 9, 9, 5, 0, 0, 1, 0, 6, 6, 6, 9, 9, 0, 6, 0, 1, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3005_valid : lpqSparseCertificateCheck lpqOrder10Cert3005 = true := by
  decide +kernel

theorem lpqOrder10Cert3005_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3005 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3005_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3005.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3005 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3005 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3005 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3005 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3005 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3005 lpqOrder10Cert3005_semantic_valid) s

theorem lpqOrder10Cert3005_real_primal_bound (x : Fin lpqOrder10Cert3005.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3005 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3005 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3005 lpqOrder10Cert3005_valid x h

def lpqOrder10Cert3006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8734,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 2, 2, 1, 2, 0, 2, 3, 3, 3, 1, 4, 2, 1, 2, 2, 0, 3, 3, 3, 1, 4, 2, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 4, 3, 3, 3, 2, 0, 2, 2, 1, 1, 4, 1, 3, 3, 2, 2, 0, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 0, 3, 1, 2, 2, 4, 4, 1, 1, 1, 3, 0, 2, 3, 2, 2, 2, 1, 1, 1, 1, 2, 0, 3, 1, 1, 1, 4, 4, 2, 2, 3, 3, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 5, 5, 0, 6, 1, 6, 8, 8, 0, 1, 5, 6, 1, 6, 6, 2, 8, 8, 0, 2, 5, 6, 2, 5, 6, 6, 3, 7, 7, 8, 3, 3, 0, 5, 6, 6, 7, 4, 7, 8, 4, 4, 0, 5, 6, 6, 7, 7, 5, 0, 5, 5, 0, 6, 6, 6, 8, 8, 0, 6, 5, 6, 0, 5, 6, 6, 7, 7, 7, 8, 7, 3, 0, 5, 6, 6, 8, 8, 8, 8, 3, 8, 0, 9, 9, 9, 7, 7, 0, 0, 5, 5, 9],
  demands := [(1, 7), (2, 7), (3, 9), (4, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(220, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3006_valid : lpqSparseCertificateCheck lpqOrder10Cert3006 = true := by
  decide +kernel

theorem lpqOrder10Cert3006_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3006 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3006_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3006.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3006 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3006 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3006 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3006 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3006 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3006 lpqOrder10Cert3006_semantic_valid) s

theorem lpqOrder10Cert3006_real_primal_bound (x : Fin lpqOrder10Cert3006.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3006 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3006 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3006 lpqOrder10Cert3006_valid x h

def lpqOrder10Cert3007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8735,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 3, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 6, 8, 8, 8, 1, 1, 6, 6, 7, 6, 2, 8, 8, 8, 2, 2, 6, 6, 5, 6, 6, 3, 8, 8, 8, 0, 3, 3, 5, 6, 6, 8, 4, 8, 8, 0, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 6, 8, 8, 8, 6, 1, 6, 6, 7, 7, 7, 8, 8, 0, 1, 7, 5, 5, 5, 6, 6, 8, 8, 8, 8, 0, 8, 3, 5, 6, 6, 9, 9, 9, 9, 0, 3, 9],
  demands := [(3, 7), (4, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3007_valid : lpqSparseCertificateCheck lpqOrder10Cert3007 = true := by
  decide +kernel

theorem lpqOrder10Cert3007_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3007 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3007_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3007.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3007 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3007 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3007 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3007 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3007 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3007 lpqOrder10Cert3007_semantic_valid) s

theorem lpqOrder10Cert3007_real_primal_bound (x : Fin lpqOrder10Cert3007.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3007 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3007 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3007 lpqOrder10Cert3007_valid x h

def lpqOrder10Cert3008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8736,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 1, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 0, 2, 2, 2, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 1, 1, 6, 6, 7, 8, 8, 0, 6, 0, 1, 1, 7, 7, 7, 8, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3008_valid : lpqSparseCertificateCheck lpqOrder10Cert3008 = true := by
  decide +kernel

theorem lpqOrder10Cert3008_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3008 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3008_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3008.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3008 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3008 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3008 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3008 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3008 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3008 lpqOrder10Cert3008_semantic_valid) s

theorem lpqOrder10Cert3008_real_primal_bound (x : Fin lpqOrder10Cert3008.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3008 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3008 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3008 lpqOrder10Cert3008_valid x h

def lpqOrder10Cert3009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8737,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 5, 5, 6, 1, 6, 8, 8, 0, 1, 1, 6, 5, 6, 6, 2, 8, 8, 0, 2, 2, 6, 5, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 0, 6, 0, 6, 5, 7, 7, 7, 8, 8, 0, 0, 7, 7, 5, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 5, 6, 6, 9, 9, 9, 8, 8, 3, 9],
  demands := [(1, 9), (2, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3009_valid : lpqSparseCertificateCheck lpqOrder10Cert3009 = true := by
  decide +kernel

theorem lpqOrder10Cert3009_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3009 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3009_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3009.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3009 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3009 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3009 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3009 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3009 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3009 lpqOrder10Cert3009_semantic_valid) s

theorem lpqOrder10Cert3009_real_primal_bound (x : Fin lpqOrder10Cert3009.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3009 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3009 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3009 lpqOrder10Cert3009_valid x h

def lpqOrder10Cert3010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8738,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 0, 0, 0, 6, 1, 6, 8, 9, 9, 1, 1, 1, 0, 6, 6, 2, 8, 9, 9, 2, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 6, 6, 9, 4, 9, 0, 0, 0, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3010_valid : lpqSparseCertificateCheck lpqOrder10Cert3010 = true := by
  decide +kernel

theorem lpqOrder10Cert3010_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3010 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3010_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3010.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3010 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3010 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3010 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3010 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3010 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3010 lpqOrder10Cert3010_semantic_valid) s

theorem lpqOrder10Cert3010_real_primal_bound (x : Fin lpqOrder10Cert3010.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3010 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3010 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3010 lpqOrder10Cert3010_valid x h

def lpqOrder10Cert3011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8749,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 5, 5, 6, 1, 6, 8, 8, 0, 1, 1, 6, 6, 6, 6, 2, 8, 8, 0, 2, 2, 6, 6, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 0, 6, 0, 6, 6, 7, 7, 7, 8, 8, 0, 0, 7, 7, 7, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 5, 6, 6, 9, 9, 9, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3011_valid : lpqSparseCertificateCheck lpqOrder10Cert3011 = true := by
  decide +kernel

theorem lpqOrder10Cert3011_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3011 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3011_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3011.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3011 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3011 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3011 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3011 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3011 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3011 lpqOrder10Cert3011_semantic_valid) s

theorem lpqOrder10Cert3011_real_primal_bound (x : Fin lpqOrder10Cert3011.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3011 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3011 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3011 lpqOrder10Cert3011_valid x h

def lpqOrder10Cert3012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8751,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 7, 9, 9, 4, 0, 2, 0, 0, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 2, 7, 7, 8, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(1, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3012_valid : lpqSparseCertificateCheck lpqOrder10Cert3012 = true := by
  decide +kernel

theorem lpqOrder10Cert3012_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3012 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3012_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3012.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3012 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3012 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3012 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3012 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3012 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3012 lpqOrder10Cert3012_semantic_valid) s

theorem lpqOrder10Cert3012_real_primal_bound (x : Fin lpqOrder10Cert3012.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3012 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3012 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3012 lpqOrder10Cert3012_valid x h

def lpqOrder10Cert3013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8752,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 8, 0, 1, 1, 0, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 6, 8, 8, 4, 0, 0, 0, 4, 2, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 6, 7, 8, 0, 0, 7, 0, 1, 8, 6, 8, 8, 8, 0, 0, 0, 8, 2, 6, 9, 9, 9, 8, 0, 1, 1, 2, 9],
  demands := [(1, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3013_valid : lpqSparseCertificateCheck lpqOrder10Cert3013 = true := by
  decide +kernel

theorem lpqOrder10Cert3013_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3013 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3013_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3013.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3013 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3013 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3013 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3013 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3013 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3013 lpqOrder10Cert3013_semantic_valid) s

theorem lpqOrder10Cert3013_real_primal_bound (x : Fin lpqOrder10Cert3013.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3013 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3013 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3013 lpqOrder10Cert3013_valid x h

def lpqOrder10Cert3014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8753,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 0, 0, 6, 1, 6, 7, 9, 0, 1, 1, 1, 0, 6, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 7, 8, 3, 9, 0, 0, 3, 3, 3, 9, 6, 9, 9, 4, 0, 0, 0, 0, 4, 5, 6, 6, 7, 9, 5, 0, 0, 0, 0, 6, 6, 6, 7, 9, 0, 6, 0, 0, 0, 7, 7, 6, 7, 9, 0, 0, 7, 0, 0, 8, 8, 8, 8, 9, 0, 0, 0, 8, 0, 9, 6, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3014_valid : lpqSparseCertificateCheck lpqOrder10Cert3014 = true := by
  decide +kernel

theorem lpqOrder10Cert3014_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3014 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3014_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3014.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3014 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3014 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3014 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3014 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3014 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3014 lpqOrder10Cert3014_semantic_valid) s

theorem lpqOrder10Cert3014_real_primal_bound (x : Fin lpqOrder10Cert3014.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3014 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3014 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3014 lpqOrder10Cert3014_valid x h

def lpqOrder10Cert3015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8757,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 2, 9, 9, 7, 7, 4, 0, 0, 4, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 9, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3015_valid : lpqSparseCertificateCheck lpqOrder10Cert3015 = true := by
  decide +kernel

theorem lpqOrder10Cert3015_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3015 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3015_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3015.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3015 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3015 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3015 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3015 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3015 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3015 lpqOrder10Cert3015_semantic_valid) s

theorem lpqOrder10Cert3015_real_primal_bound (x : Fin lpqOrder10Cert3015.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3015 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3015 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3015 lpqOrder10Cert3015_valid x h

def lpqOrder10Cert3016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8758,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 6, 8, 9, 8, 5, 0, 1, 0, 0, 6, 6, 8, 9, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3016_valid : lpqSparseCertificateCheck lpqOrder10Cert3016 = true := by
  decide +kernel

theorem lpqOrder10Cert3016_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3016 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3016_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3016.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3016 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3016 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3016 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3016 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3016 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3016 lpqOrder10Cert3016_semantic_valid) s

theorem lpqOrder10Cert3016_real_primal_bound (x : Fin lpqOrder10Cert3016.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3016 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3016 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3016 lpqOrder10Cert3016_valid x h

def lpqOrder10Cert3017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8759,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 7, 7, 8, 0, 1, 1, 1, 0, 7, 7, 2, 7, 8, 0, 1, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 7, 7, 8, 0, 6, 1, 1, 0, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 9)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3017_valid : lpqSparseCertificateCheck lpqOrder10Cert3017 = true := by
  decide +kernel

theorem lpqOrder10Cert3017_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3017 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3017_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3017.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3017 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3017 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3017 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3017 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3017 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3017 lpqOrder10Cert3017_semantic_valid) s

theorem lpqOrder10Cert3017_real_primal_bound (x : Fin lpqOrder10Cert3017.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3017 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3017 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3017 lpqOrder10Cert3017_valid x h

def lpqOrder10Cert3018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8761,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 1, 2, 3, 2, 0, 2, 2, 3, 3, 1, 1, 2, 1, 2, 2, 0, 2, 3, 3, 1, 3, 2, 1, 2, 2, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 2, 1, 3, 3, 3, 2, 0, 2, 2, 1, 2, 1, 1, 1, 3, 2, 2, 0, 2, 1, 2, 1, 1, 3, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 1, 3, 1, 1, 1, 2, 2, 2, 2, 1, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 5, 8, 6, 1, 6, 7, 8, 0, 1, 1, 6, 1, 6, 6, 2, 9, 8, 0, 2, 0, 6, 2, 7, 7, 9, 3, 8, 0, 0, 3, 7, 3, 5, 6, 6, 7, 4, 8, 8, 8, 4, 8, 5, 6, 6, 7, 8, 5, 0, 0, 5, 8, 6, 6, 6, 7, 8, 0, 6, 0, 6, 1, 7, 7, 6, 7, 8, 0, 0, 7, 7, 1, 5, 6, 6, 7, 8, 8, 8, 8, 8, 8, 6, 9, 9, 9, 8, 8, 1, 1, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3018_valid : lpqSparseCertificateCheck lpqOrder10Cert3018 = true := by
  decide +kernel

theorem lpqOrder10Cert3018_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3018 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3018_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3018.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3018 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3018 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3018 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3018 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3018 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3018 lpqOrder10Cert3018_semantic_valid) s

theorem lpqOrder10Cert3018_real_primal_bound (x : Fin lpqOrder10Cert3018.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3018 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3018 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3018 lpqOrder10Cert3018_valid x h

def lpqOrder10Cert3019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8762,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 0, 0, 6, 1, 6, 7, 9, 0, 1, 1, 1, 1, 6, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 7, 8, 3, 9, 0, 0, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 0, 0, 4, 5, 6, 6, 7, 9, 5, 0, 0, 0, 0, 6, 6, 6, 7, 9, 0, 6, 0, 0, 0, 7, 7, 6, 7, 9, 0, 0, 7, 0, 0, 8, 8, 8, 8, 9, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3019_valid : lpqSparseCertificateCheck lpqOrder10Cert3019 = true := by
  decide +kernel

theorem lpqOrder10Cert3019_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3019 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3019_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3019.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3019 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3019 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3019 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3019 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3019 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3019 lpqOrder10Cert3019_semantic_valid) s

theorem lpqOrder10Cert3019_real_primal_bound (x : Fin lpqOrder10Cert3019.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3019 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3019 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3019 lpqOrder10Cert3019_valid x h

def lpqOrder10Cert3020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8764,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 1, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 7, 7, 8, 3, 9, 0, 1, 3, 3, 3, 7, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 1, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 8, 7, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3020_valid : lpqSparseCertificateCheck lpqOrder10Cert3020 = true := by
  decide +kernel

theorem lpqOrder10Cert3020_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3020 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3020_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3020.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3020 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3020 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3020 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3020 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3020 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3020 lpqOrder10Cert3020_semantic_valid) s

theorem lpqOrder10Cert3020_real_primal_bound (x : Fin lpqOrder10Cert3020.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3020 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3020 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3020 lpqOrder10Cert3020_valid x h

def lpqOrder10Cert3021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8765,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 7, 9, 0, 2, 2, 2, 1, 8, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 8, 9, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 1, 1, 8, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 8, 9, 9, 0, 1, 1, 0, 9],
  demands := [(2, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3021_valid : lpqSparseCertificateCheck lpqOrder10Cert3021 = true := by
  decide +kernel

theorem lpqOrder10Cert3021_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3021 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3021_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3021.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3021 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3021 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3021 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3021 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3021 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3021 lpqOrder10Cert3021_semantic_valid) s

theorem lpqOrder10Cert3021_real_primal_bound (x : Fin lpqOrder10Cert3021.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3021 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3021 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3021 lpqOrder10Cert3021_valid x h

def lpqOrder10Cert3022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8766,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 0, 2, 1, 7, 7, 6, 3, 9, 0, 0, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 6, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 7, 8, 0, 0, 0, 8, 1, 6, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(2, 3), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3022_valid : lpqSparseCertificateCheck lpqOrder10Cert3022 = true := by
  decide +kernel

theorem lpqOrder10Cert3022_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3022 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3022_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3022.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3022 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3022 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3022 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3022 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3022 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3022 lpqOrder10Cert3022_semantic_valid) s

theorem lpqOrder10Cert3022_real_primal_bound (x : Fin lpqOrder10Cert3022.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3022 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3022 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3022 lpqOrder10Cert3022_valid x h

def lpqOrder10Cert3023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8767,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 9, 0, 1, 1, 0, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 1, 8, 9, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 6, 7, 8, 0, 0, 7, 0, 1, 8, 6, 8, 8, 8, 0, 0, 0, 8, 2, 6, 9, 9, 7, 9, 0, 1, 1, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3023_valid : lpqSparseCertificateCheck lpqOrder10Cert3023 = true := by
  decide +kernel

theorem lpqOrder10Cert3023_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3023 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3023_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3023.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3023 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3023 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3023 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3023 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3023 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3023 lpqOrder10Cert3023_semantic_valid) s

theorem lpqOrder10Cert3023_real_primal_bound (x : Fin lpqOrder10Cert3023.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3023 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3023 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3023 lpqOrder10Cert3023_valid x h

end Erdos23
