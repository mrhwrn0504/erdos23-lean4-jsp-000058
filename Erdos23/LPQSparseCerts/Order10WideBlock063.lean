module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8768,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 1, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 6, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3024_valid : lpqSparseCertificateCheck lpqOrder10Cert3024 = true := by
  decide +kernel

theorem lpqOrder10Cert3024_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3024 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3024_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3024.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3024 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3024 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3024 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3024 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3024 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3024 lpqOrder10Cert3024_semantic_valid) s

theorem lpqOrder10Cert3024_real_primal_bound (x : Fin lpqOrder10Cert3024.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3024 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3024 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3024 lpqOrder10Cert3024_valid x h

def lpqOrder10Cert3025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8774,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 0, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3025_valid : lpqSparseCertificateCheck lpqOrder10Cert3025 = true := by
  decide +kernel

theorem lpqOrder10Cert3025_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3025 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3025_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3025.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3025 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3025 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3025 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3025 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3025 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3025 lpqOrder10Cert3025_semantic_valid) s

theorem lpqOrder10Cert3025_real_primal_bound (x : Fin lpqOrder10Cert3025.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3025 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3025 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3025 lpqOrder10Cert3025_valid x h

def lpqOrder10Cert3026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8775,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 9, 8, 0, 2, 0, 2, 2, 7, 7, 9, 3, 9, 0, 0, 3, 0, 3, 8, 8, 8, 9, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 7, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3026_valid : lpqSparseCertificateCheck lpqOrder10Cert3026 = true := by
  decide +kernel

theorem lpqOrder10Cert3026_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3026 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3026_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3026.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3026 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3026 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3026 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3026 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3026 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3026 lpqOrder10Cert3026_semantic_valid) s

theorem lpqOrder10Cert3026_real_primal_bound (x : Fin lpqOrder10Cert3026.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3026 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3026 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3026 lpqOrder10Cert3026_valid x h

def lpqOrder10Cert3027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8777,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 0, 2, 6, 1, 6, 7, 9, 0, 1, 1, 1, 2, 6, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 7, 8, 3, 9, 0, 0, 3, 3, 3, 6, 6, 9, 9, 4, 0, 2, 3, 2, 4, 5, 6, 6, 7, 9, 5, 0, 0, 0, 2, 6, 6, 6, 7, 9, 0, 6, 0, 0, 2, 7, 7, 6, 7, 9, 0, 0, 7, 0, 3, 8, 8, 8, 8, 9, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 4), (1, 4), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3027_valid : lpqSparseCertificateCheck lpqOrder10Cert3027 = true := by
  decide +kernel

theorem lpqOrder10Cert3027_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3027 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3027_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3027.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3027 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3027 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3027 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3027 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3027 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3027 lpqOrder10Cert3027_semantic_valid) s

theorem lpqOrder10Cert3027_real_primal_bound (x : Fin lpqOrder10Cert3027.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3027 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3027 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3027 lpqOrder10Cert3027_valid x h

def lpqOrder10Cert3028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8778,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 2, 6, 1, 6, 7, 8, 0, 1, 1, 1, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 1, 2, 6, 6, 6, 7, 8, 0, 6, 0, 1, 2, 7, 7, 6, 7, 8, 0, 0, 7, 1, 3, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3028_valid : lpqSparseCertificateCheck lpqOrder10Cert3028 = true := by
  decide +kernel

theorem lpqOrder10Cert3028_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3028 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3028_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3028.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3028 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3028 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3028 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3028 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3028 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3028 lpqOrder10Cert3028_semantic_valid) s

theorem lpqOrder10Cert3028_real_primal_bound (x : Fin lpqOrder10Cert3028.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3028 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3028 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3028 lpqOrder10Cert3028_valid x h

def lpqOrder10Cert3029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8779,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 2, 6, 1, 6, 7, 8, 0, 1, 1, 1, 2, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 2, 6, 6, 6, 7, 8, 0, 6, 0, 0, 2, 7, 7, 6, 7, 8, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3029_valid : lpqSparseCertificateCheck lpqOrder10Cert3029 = true := by
  decide +kernel

theorem lpqOrder10Cert3029_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3029 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3029_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3029.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3029 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3029 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3029 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3029 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3029 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3029 lpqOrder10Cert3029_semantic_valid) s

theorem lpqOrder10Cert3029_real_primal_bound (x : Fin lpqOrder10Cert3029.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3029 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3029 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3029 lpqOrder10Cert3029_valid x h

def lpqOrder10Cert3030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8785,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 0, 7, 7, 2, 7, 8, 9, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3030_valid : lpqSparseCertificateCheck lpqOrder10Cert3030 = true := by
  decide +kernel

theorem lpqOrder10Cert3030_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3030 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3030_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3030.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3030 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3030 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3030 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3030 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3030 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3030 lpqOrder10Cert3030_semantic_valid) s

theorem lpqOrder10Cert3030_real_primal_bound (x : Fin lpqOrder10Cert3030.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3030 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3030 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3030 lpqOrder10Cert3030_valid x h

def lpqOrder10Cert3031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8787,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 0, 1, 6, 1, 6, 7, 9, 0, 1, 1, 1, 1, 6, 6, 2, 8, 9, 0, 2, 0, 2, 2, 7, 7, 8, 3, 9, 0, 0, 3, 3, 3, 6, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 6, 6, 7, 9, 5, 0, 0, 0, 1, 6, 6, 6, 7, 9, 0, 6, 0, 0, 1, 7, 7, 6, 7, 9, 0, 0, 7, 0, 1, 8, 8, 8, 8, 9, 0, 0, 0, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3031_valid : lpqSparseCertificateCheck lpqOrder10Cert3031 = true := by
  decide +kernel

theorem lpqOrder10Cert3031_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3031 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3031_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3031.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3031 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3031 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3031 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3031 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3031 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3031 lpqOrder10Cert3031_semantic_valid) s

theorem lpqOrder10Cert3031_real_primal_bound (x : Fin lpqOrder10Cert3031.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3031 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3031 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3031 lpqOrder10Cert3031_valid x h

def lpqOrder10Cert3032 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8788,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 9, 0, 1, 1, 0, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 6, 7, 8, 0, 0, 7, 0, 1, 8, 6, 8, 8, 8, 0, 0, 0, 8, 2, 6, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3032_valid : lpqSparseCertificateCheck lpqOrder10Cert3032 = true := by
  decide +kernel

theorem lpqOrder10Cert3032_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3032 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3032_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3032.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3032 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3032 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3032 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3032 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3032 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3032 lpqOrder10Cert3032_semantic_valid) s

theorem lpqOrder10Cert3032_real_primal_bound (x : Fin lpqOrder10Cert3032.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3032 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3032 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3032 lpqOrder10Cert3032_valid x h

def lpqOrder10Cert3033 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8789,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 8, 0, 0, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 9, 5, 0, 0, 1, 0, 6, 6, 6, 7, 9, 0, 6, 0, 1, 0, 7, 7, 6, 7, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3033_valid : lpqSparseCertificateCheck lpqOrder10Cert3033 = true := by
  decide +kernel

theorem lpqOrder10Cert3033_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3033 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3033_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3033.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3033 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3033 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3033 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3033 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3033 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3033 lpqOrder10Cert3033_semantic_valid) s

theorem lpqOrder10Cert3033_real_primal_bound (x : Fin lpqOrder10Cert3033.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3033 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3033 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3033 lpqOrder10Cert3033_valid x h

def lpqOrder10Cert3034 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8866,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 0, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 8, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3034_valid : lpqSparseCertificateCheck lpqOrder10Cert3034 = true := by
  decide +kernel

theorem lpqOrder10Cert3034_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3034 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3034_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3034.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3034 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3034 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3034 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3034 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3034 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3034 lpqOrder10Cert3034_semantic_valid) s

theorem lpqOrder10Cert3034_real_primal_bound (x : Fin lpqOrder10Cert3034.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3034 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3034 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3034 lpqOrder10Cert3034_valid x h

def lpqOrder10Cert3035 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8868,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 0, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3035_valid : lpqSparseCertificateCheck lpqOrder10Cert3035 = true := by
  decide +kernel

theorem lpqOrder10Cert3035_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3035 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3035_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3035.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3035 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3035 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3035 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3035 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3035 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3035 lpqOrder10Cert3035_semantic_valid) s

theorem lpqOrder10Cert3035_real_primal_bound (x : Fin lpqOrder10Cert3035.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3035 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3035 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3035 lpqOrder10Cert3035_valid x h

def lpqOrder10Cert3036 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8869,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3036_valid : lpqSparseCertificateCheck lpqOrder10Cert3036 = true := by
  decide +kernel

theorem lpqOrder10Cert3036_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3036 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3036_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3036.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3036 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3036 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3036 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3036 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3036 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3036 lpqOrder10Cert3036_semantic_valid) s

theorem lpqOrder10Cert3036_real_primal_bound (x : Fin lpqOrder10Cert3036.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3036 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3036 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3036 lpqOrder10Cert3036_valid x h

def lpqOrder10Cert3037 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8871,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 3, 1, 3, 3, 3, 5, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 1, 5, 6, 6, 7, 8, 5, 0, 0, 1, 0, 6, 6, 6, 7, 8, 0, 6, 0, 1, 0, 7, 7, 7, 7, 8, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 8, 0, 0, 0, 1, 9],
  demands := [(0, 4), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3037_valid : lpqSparseCertificateCheck lpqOrder10Cert3037 = true := by
  decide +kernel

theorem lpqOrder10Cert3037_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3037 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3037_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3037.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3037 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3037 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3037 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3037 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3037 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3037 lpqOrder10Cert3037_semantic_valid) s

theorem lpqOrder10Cert3037_real_primal_bound (x : Fin lpqOrder10Cert3037.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3037 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3037 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3037 lpqOrder10Cert3037_valid x h

def lpqOrder10Cert3038 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8872,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 9, 5, 0, 0, 1, 0, 6, 6, 6, 7, 9, 0, 6, 0, 1, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 7, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3038_valid : lpqSparseCertificateCheck lpqOrder10Cert3038 = true := by
  decide +kernel

theorem lpqOrder10Cert3038_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3038 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3038_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3038.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3038 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3038 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3038 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3038 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3038 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3038 lpqOrder10Cert3038_semantic_valid) s

theorem lpqOrder10Cert3038_real_primal_bound (x : Fin lpqOrder10Cert3038.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3038 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3038 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3038 lpqOrder10Cert3038_valid x h

def lpqOrder10Cert3039 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8873,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 9, 5, 0, 0, 1, 0, 6, 6, 6, 7, 9, 0, 6, 0, 1, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3039_valid : lpqSparseCertificateCheck lpqOrder10Cert3039 = true := by
  decide +kernel

theorem lpqOrder10Cert3039_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3039 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3039_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3039.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3039 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3039 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3039 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3039 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3039 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3039 lpqOrder10Cert3039_semantic_valid) s

theorem lpqOrder10Cert3039_real_primal_bound (x : Fin lpqOrder10Cert3039.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3039 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3039 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3039 lpqOrder10Cert3039_valid x h

def lpqOrder10Cert3040 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8887,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 3, 1, 3, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 1, 6, 1, 6, 8, 7, 0, 1, 0, 1, 1, 6, 6, 2, 8, 7, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 6, 6, 7, 4, 0, 0, 4, 0, 3, 5, 6, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 6, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 7, 0, 0, 0, 8, 1, 6, 9, 9, 9, 7, 0, 1, 3, 1, 9],
  demands := [(1, 4), (2, 4), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3040_valid : lpqSparseCertificateCheck lpqOrder10Cert3040 = true := by
  decide +kernel

theorem lpqOrder10Cert3040_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3040 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3040_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3040.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3040 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3040 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3040 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3040 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3040 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3040 lpqOrder10Cert3040_semantic_valid) s

theorem lpqOrder10Cert3040_real_primal_bound (x : Fin lpqOrder10Cert3040.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3040 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3040 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3040 lpqOrder10Cert3040_valid x h

def lpqOrder10Cert3041 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8888,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 1, 6, 1, 6, 8, 8, 0, 1, 0, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 8, 8, 7, 4, 0, 0, 4, 4, 3, 5, 6, 6, 7, 7, 5, 0, 0, 1, 1, 6, 6, 6, 7, 7, 0, 6, 0, 1, 1, 7, 6, 6, 7, 7, 0, 0, 7, 3, 3, 6, 8, 8, 8, 8, 0, 1, 3, 8, 1, 6, 9, 9, 9, 8, 0, 1, 3, 1, 9],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3041_valid : lpqSparseCertificateCheck lpqOrder10Cert3041 = true := by
  decide +kernel

theorem lpqOrder10Cert3041_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3041 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3041_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3041.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3041 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3041 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3041 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3041 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3041 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3041 lpqOrder10Cert3041_semantic_valid) s

theorem lpqOrder10Cert3041_real_primal_bound (x : Fin lpqOrder10Cert3041.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3041 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3041 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3041 lpqOrder10Cert3041_valid x h

def lpqOrder10Cert3042 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8889,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 1, 6, 1, 6, 8, 8, 0, 1, 0, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 8, 8, 7, 4, 0, 0, 4, 4, 3, 5, 6, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 6, 6, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 8, 0, 1, 3, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3042_valid : lpqSparseCertificateCheck lpqOrder10Cert3042 = true := by
  decide +kernel

theorem lpqOrder10Cert3042_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3042 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3042_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3042.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3042 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3042 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3042 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3042 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3042 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3042 lpqOrder10Cert3042_semantic_valid) s

theorem lpqOrder10Cert3042_real_primal_bound (x : Fin lpqOrder10Cert3042.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3042 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3042 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3042 lpqOrder10Cert3042_valid x h

def lpqOrder10Cert3043 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8896,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 0, 7, 7, 2, 7, 9, 8, 0, 2, 0, 2, 7, 7, 7, 3, 9, 8, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 7, 7, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 8, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3043_valid : lpqSparseCertificateCheck lpqOrder10Cert3043 = true := by
  decide +kernel

theorem lpqOrder10Cert3043_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3043 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3043_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3043.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3043 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3043 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3043 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3043 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3043 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3043 lpqOrder10Cert3043_semantic_valid) s

theorem lpqOrder10Cert3043_real_primal_bound (x : Fin lpqOrder10Cert3043.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3043 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3043 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3043 lpqOrder10Cert3043_valid x h

def lpqOrder10Cert3044 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8898,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 0, 6, 6, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 9, 5, 0, 0, 1, 0, 6, 6, 6, 7, 9, 0, 6, 0, 1, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 3, 9, 6, 6, 9, 9, 0, 0, 0, 3, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3044_valid : lpqSparseCertificateCheck lpqOrder10Cert3044 = true := by
  decide +kernel

theorem lpqOrder10Cert3044_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3044 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3044_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3044.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3044 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3044 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3044 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3044 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3044 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3044 lpqOrder10Cert3044_semantic_valid) s

theorem lpqOrder10Cert3044_real_primal_bound (x : Fin lpqOrder10Cert3044.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3044 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3044 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3044 lpqOrder10Cert3044_valid x h

def lpqOrder10Cert3045 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8899,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 1, 6, 1, 6, 8, 8, 0, 1, 0, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 8, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 1, 1, 6, 6, 6, 7, 7, 0, 6, 0, 1, 1, 7, 6, 6, 7, 7, 0, 0, 7, 3, 3, 6, 8, 8, 8, 8, 0, 1, 3, 8, 1, 6, 9, 9, 9, 9, 0, 1, 3, 1, 9],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3045_valid : lpqSparseCertificateCheck lpqOrder10Cert3045 = true := by
  decide +kernel

theorem lpqOrder10Cert3045_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3045 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3045_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3045.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3045 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3045 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3045 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3045 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3045 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3045 lpqOrder10Cert3045_semantic_valid) s

theorem lpqOrder10Cert3045_real_primal_bound (x : Fin lpqOrder10Cert3045.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3045 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3045 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3045 lpqOrder10Cert3045_valid x h

def lpqOrder10Cert3046 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8900,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 0, 6, 1, 6, 8, 8, 0, 1, 0, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 8, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 6, 6, 7, 7, 0, 0, 7, 3, 0, 6, 8, 8, 8, 8, 0, 1, 3, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3046_valid : lpqSparseCertificateCheck lpqOrder10Cert3046 = true := by
  decide +kernel

theorem lpqOrder10Cert3046_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3046 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3046_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3046.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3046 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3046 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3046 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3046 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3046 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3046 lpqOrder10Cert3046_semantic_valid) s

theorem lpqOrder10Cert3046_real_primal_bound (x : Fin lpqOrder10Cert3046.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3046 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3046 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3046 lpqOrder10Cert3046_valid x h

def lpqOrder10Cert3047 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8940,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3047_valid : lpqSparseCertificateCheck lpqOrder10Cert3047 = true := by
  decide +kernel

theorem lpqOrder10Cert3047_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3047 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3047_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3047.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3047 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3047 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3047 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3047 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3047 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3047 lpqOrder10Cert3047_semantic_valid) s

theorem lpqOrder10Cert3047_real_primal_bound (x : Fin lpqOrder10Cert3047.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3047 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3047 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3047 lpqOrder10Cert3047_valid x h

def lpqOrder10Cert3048 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8942,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3048_valid : lpqSparseCertificateCheck lpqOrder10Cert3048 = true := by
  decide +kernel

theorem lpqOrder10Cert3048_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3048 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3048_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3048.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3048 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3048 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3048 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3048 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3048 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3048 lpqOrder10Cert3048_semantic_valid) s

theorem lpqOrder10Cert3048_real_primal_bound (x : Fin lpqOrder10Cert3048.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3048 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3048 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3048 lpqOrder10Cert3048_valid x h

def lpqOrder10Cert3049 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8960,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 9, 0, 0, 1, 1, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 9, 7, 7, 3, 7, 0, 1, 3, 3, 3, 9, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 6, 9, 9, 5, 0, 1, 1, 0, 6, 6, 6, 9, 9, 0, 6, 1, 1, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [(5, 7), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3049_valid : lpqSparseCertificateCheck lpqOrder10Cert3049 = true := by
  decide +kernel

theorem lpqOrder10Cert3049_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3049 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3049_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3049.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3049 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3049 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3049 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3049 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3049 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3049 lpqOrder10Cert3049_semantic_valid) s

theorem lpqOrder10Cert3049_real_primal_bound (x : Fin lpqOrder10Cert3049.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3049 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3049 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3049 lpqOrder10Cert3049_valid x h

def lpqOrder10Cert3050 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 8963,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 1, 0, 0, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 6, 6, 8, 8, 5, 0, 1, 0, 0, 6, 6, 6, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3050_valid : lpqSparseCertificateCheck lpqOrder10Cert3050 = true := by
  decide +kernel

theorem lpqOrder10Cert3050_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3050 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3050_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3050.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3050 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3050 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3050 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3050 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3050 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3050 lpqOrder10Cert3050_semantic_valid) s

theorem lpqOrder10Cert3050_real_primal_bound (x : Fin lpqOrder10Cert3050.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3050 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3050 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3050 lpqOrder10Cert3050_valid x h

def lpqOrder10Cert3051 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9034,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 2, 2, 1, 2, 0, 2, 3, 3, 3, 1, 2, 2, 1, 2, 2, 0, 3, 3, 3, 1, 2, 2, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 2, 3, 3, 3, 2, 0, 2, 2, 1, 1, 2, 1, 3, 3, 2, 2, 0, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 0, 3, 1, 2, 2, 2, 2, 1, 1, 1, 3, 0, 2, 1, 2, 2, 2, 1, 1, 1, 1, 2, 0, 3, 1, 1, 1, 2, 2, 2, 2, 1, 3, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 5, 5, 0, 6, 1, 6, 8, 8, 0, 1, 9, 6, 1, 6, 6, 2, 8, 8, 0, 2, 9, 6, 2, 5, 9, 9, 3, 7, 7, 8, 3, 3, 7, 5, 9, 9, 7, 4, 7, 8, 4, 4, 7, 5, 6, 6, 7, 7, 5, 0, 5, 5, 0, 6, 6, 6, 8, 8, 0, 6, 5, 6, 0, 5, 9, 9, 7, 7, 7, 8, 7, 3, 7, 5, 6, 6, 8, 8, 8, 8, 3, 8, 7, 9, 9, 9, 7, 7, 0, 0, 9, 5, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3051_valid : lpqSparseCertificateCheck lpqOrder10Cert3051 = true := by
  decide +kernel

theorem lpqOrder10Cert3051_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3051 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3051_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3051.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3051 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3051 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3051 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3051 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3051 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3051 lpqOrder10Cert3051_semantic_valid) s

theorem lpqOrder10Cert3051_real_primal_bound (x : Fin lpqOrder10Cert3051.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3051 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3051 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3051 lpqOrder10Cert3051_valid x h

def lpqOrder10Cert3052 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9035,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 0, 5, 5, 6, 1, 6, 8, 8, 0, 1, 1, 6, 6, 6, 6, 2, 8, 8, 0, 2, 2, 6, 6, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 6, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 0, 6, 0, 6, 6, 7, 7, 7, 8, 8, 0, 0, 7, 7, 5, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 5, 6, 6, 9, 9, 9, 9, 8, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3052_valid : lpqSparseCertificateCheck lpqOrder10Cert3052 = true := by
  decide +kernel

theorem lpqOrder10Cert3052_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3052 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3052_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3052.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3052 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3052 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3052 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3052 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3052 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3052 lpqOrder10Cert3052_semantic_valid) s

theorem lpqOrder10Cert3052_real_primal_bound (x : Fin lpqOrder10Cert3052.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3052 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3052 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3052 lpqOrder10Cert3052_valid x h

def lpqOrder10Cert3053 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9058,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 1, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 7, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3053_valid : lpqSparseCertificateCheck lpqOrder10Cert3053 = true := by
  decide +kernel

theorem lpqOrder10Cert3053_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3053 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3053_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3053.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3053 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3053 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3053 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3053 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3053 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3053 lpqOrder10Cert3053_semantic_valid) s

theorem lpqOrder10Cert3053_real_primal_bound (x : Fin lpqOrder10Cert3053.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3053 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3053 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3053 lpqOrder10Cert3053_valid x h

def lpqOrder10Cert3054 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9061,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 1, 0, 6, 1, 8, 8, 8, 0, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 0, 5, 6, 7, 7, 7, 5, 0, 0, 1, 0, 6, 6, 7, 7, 7, 0, 6, 0, 1, 0, 7, 6, 7, 7, 7, 0, 0, 7, 2, 0, 6, 8, 8, 8, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 7, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3054_valid : lpqSparseCertificateCheck lpqOrder10Cert3054 = true := by
  decide +kernel

theorem lpqOrder10Cert3054_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3054 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3054_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3054.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3054 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3054 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3054 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3054 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3054 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3054 lpqOrder10Cert3054_semantic_valid) s

theorem lpqOrder10Cert3054_real_primal_bound (x : Fin lpqOrder10Cert3054.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3054 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3054 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3054 lpqOrder10Cert3054_valid x h

def lpqOrder10Cert3055 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9062,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 7, 6, 2, 7, 9, 0, 2, 2, 2, 1, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 7, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3055_valid : lpqSparseCertificateCheck lpqOrder10Cert3055 = true := by
  decide +kernel

theorem lpqOrder10Cert3055_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3055 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3055_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3055.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3055 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3055 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3055 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3055 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3055 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3055 lpqOrder10Cert3055_semantic_valid) s

theorem lpqOrder10Cert3055_real_primal_bound (x : Fin lpqOrder10Cert3055.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3055 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3055 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3055 lpqOrder10Cert3055_valid x h

def lpqOrder10Cert3056 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9063,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 1, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 7, 6, 2, 7, 9, 0, 2, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 7, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 1, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 1, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3056_valid : lpqSparseCertificateCheck lpqOrder10Cert3056 = true := by
  decide +kernel

theorem lpqOrder10Cert3056_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3056 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3056_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3056.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3056 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3056 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3056 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3056 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3056 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3056 lpqOrder10Cert3056_semantic_valid) s

theorem lpqOrder10Cert3056_real_primal_bound (x : Fin lpqOrder10Cert3056.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3056 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3056 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3056 lpqOrder10Cert3056_valid x h

def lpqOrder10Cert3057 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9064,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 1, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 1, 6, 6, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 7, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3057_valid : lpqSparseCertificateCheck lpqOrder10Cert3057 = true := by
  decide +kernel

theorem lpqOrder10Cert3057_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3057 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3057_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3057.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3057 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3057 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3057 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3057 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3057 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3057 lpqOrder10Cert3057_semantic_valid) s

theorem lpqOrder10Cert3057_real_primal_bound (x : Fin lpqOrder10Cert3057.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3057 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3057 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3057 lpqOrder10Cert3057_valid x h

def lpqOrder10Cert3058 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9068,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 6, 6, 9, 0, 1, 1, 1, 1, 7, 6, 2, 6, 9, 0, 2, 2, 2, 1, 8, 6, 6, 3, 9, 0, 3, 1, 3, 3, 9, 9, 7, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 6, 6, 9, 0, 6, 1, 1, 1, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3058_valid : lpqSparseCertificateCheck lpqOrder10Cert3058 = true := by
  decide +kernel

theorem lpqOrder10Cert3058_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3058 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3058_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3058.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3058 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3058 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3058 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3058 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3058 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3058 lpqOrder10Cert3058_semantic_valid) s

theorem lpqOrder10Cert3058_real_primal_bound (x : Fin lpqOrder10Cert3058.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3058 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3058 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3058 lpqOrder10Cert3058_valid x h

def lpqOrder10Cert3059 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9069,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 1, 5, 6, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 7, 6, 7, 7, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 7, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3059_valid : lpqSparseCertificateCheck lpqOrder10Cert3059 = true := by
  decide +kernel

theorem lpqOrder10Cert3059_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3059 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3059_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3059.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3059 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3059 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3059 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3059 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3059 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3059 lpqOrder10Cert3059_semantic_valid) s

theorem lpqOrder10Cert3059_real_primal_bound (x : Fin lpqOrder10Cert3059.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3059 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3059 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3059 lpqOrder10Cert3059_valid x h

def lpqOrder10Cert3060 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9073,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 0, 0, 1, 0, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 1, 5, 6, 6, 8, 8, 5, 0, 1, 0, 1, 6, 6, 6, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 6, 9, 9, 9, 7, 0, 1, 1, 1, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3060_valid : lpqSparseCertificateCheck lpqOrder10Cert3060 = true := by
  decide +kernel

theorem lpqOrder10Cert3060_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3060 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3060_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3060.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3060 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3060 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3060 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3060 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3060 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3060 lpqOrder10Cert3060_semantic_valid) s

theorem lpqOrder10Cert3060_real_primal_bound (x : Fin lpqOrder10Cert3060.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3060 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3060 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3060 lpqOrder10Cert3060_valid x h

def lpqOrder10Cert3061 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9077,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 1, 5, 6, 6, 7, 7, 5, 0, 0, 0, 1, 6, 6, 6, 7, 7, 0, 6, 0, 0, 1, 7, 7, 7, 7, 7, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 6, 9, 9, 9, 7, 0, 1, 1, 1, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3061_valid : lpqSparseCertificateCheck lpqOrder10Cert3061 = true := by
  decide +kernel

theorem lpqOrder10Cert3061_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3061 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3061_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3061.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3061 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3061 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3061 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3061 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3061 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3061 lpqOrder10Cert3061_semantic_valid) s

theorem lpqOrder10Cert3061_real_primal_bound (x : Fin lpqOrder10Cert3061.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3061 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3061 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3061 lpqOrder10Cert3061_valid x h

def lpqOrder10Cert3062 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9106,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 0, 7, 6, 2, 7, 9, 0, 2, 2, 2, 0, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 7, 7, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 0, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 7, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (2, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3062_valid : lpqSparseCertificateCheck lpqOrder10Cert3062 = true := by
  decide +kernel

theorem lpqOrder10Cert3062_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3062 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3062_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3062.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3062 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3062 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3062 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3062 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3062 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3062 lpqOrder10Cert3062_semantic_valid) s

theorem lpqOrder10Cert3062_real_primal_bound (x : Fin lpqOrder10Cert3062.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3062 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3062 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3062 lpqOrder10Cert3062_valid x h

def lpqOrder10Cert3063 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9107,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 4, 4, 5, 1, 5, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 4, 2, 2, 1, 3, 5, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 6, 7, 7, 0, 1, 0, 0, 0, 8, 1, 6, 8, 8, 0, 1, 0, 1, 1, 8, 6, 2, 8, 8, 0, 2, 0, 1, 1, 7, 8, 6, 3, 7, 0, 1, 3, 3, 3, 7, 8, 6, 7, 4, 0, 1, 4, 4, 4, 5, 8, 6, 7, 7, 5, 1, 0, 0, 0, 8, 6, 6, 8, 8, 0, 6, 0, 1, 1, 7, 8, 6, 7, 7, 0, 1, 7, 0, 0, 8, 8, 6, 8, 8, 0, 1, 0, 8, 0, 9, 9, 6, 9, 9, 0, 1, 0, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3063_valid : lpqSparseCertificateCheck lpqOrder10Cert3063 = true := by
  decide +kernel

theorem lpqOrder10Cert3063_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3063 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3063_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3063.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3063 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3063 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3063 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3063 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3063 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3063 lpqOrder10Cert3063_semantic_valid) s

theorem lpqOrder10Cert3063_real_primal_bound (x : Fin lpqOrder10Cert3063.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3063 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3063 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3063 lpqOrder10Cert3063_valid x h

def lpqOrder10Cert3064 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9108,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 3, 1, 3, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 0, 0, 6, 1, 6, 8, 7, 0, 1, 0, 1, 1, 6, 6, 2, 8, 7, 0, 2, 0, 2, 2, 7, 8, 8, 3, 7, 0, 0, 3, 3, 3, 7, 6, 6, 7, 4, 0, 0, 4, 0, 0, 5, 6, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 6, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 7, 0, 0, 0, 8, 0, 9, 9, 9, 9, 7, 0, 0, 0, 0, 9],
  demands := [(1, 4), (2, 4)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3064_valid : lpqSparseCertificateCheck lpqOrder10Cert3064 = true := by
  decide +kernel

theorem lpqOrder10Cert3064_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3064 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3064_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3064.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3064 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3064 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3064 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3064 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3064 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3064 lpqOrder10Cert3064_semantic_valid) s

theorem lpqOrder10Cert3064_real_primal_bound (x : Fin lpqOrder10Cert3064.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3064 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3064 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3064 lpqOrder10Cert3064_valid x h

def lpqOrder10Cert3065 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9113,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 0, 0, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3065_valid : lpqSparseCertificateCheck lpqOrder10Cert3065 = true := by
  decide +kernel

theorem lpqOrder10Cert3065_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3065 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3065_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3065.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3065 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3065 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3065 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3065 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3065 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3065 lpqOrder10Cert3065_semantic_valid) s

theorem lpqOrder10Cert3065_real_primal_bound (x : Fin lpqOrder10Cert3065.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3065 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3065 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3065 lpqOrder10Cert3065_valid x h

def lpqOrder10Cert3066 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9114,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 7, 0, 0, 2, 2, 2, 8, 8, 7, 3, 7, 0, 0, 3, 3, 3, 9, 8, 7, 7, 4, 0, 0, 4, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 7, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3066_valid : lpqSparseCertificateCheck lpqOrder10Cert3066 = true := by
  decide +kernel

theorem lpqOrder10Cert3066_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3066 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3066_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3066.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3066 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3066 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3066 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3066 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3066 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3066 lpqOrder10Cert3066_semantic_valid) s

theorem lpqOrder10Cert3066_real_primal_bound (x : Fin lpqOrder10Cert3066.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3066 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3066 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3066 lpqOrder10Cert3066_valid x h

def lpqOrder10Cert3067 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9115,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 7, 0, 1, 0, 0, 0, 8, 1, 8, 8, 7, 0, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 1, 2, 2, 2, 7, 8, 7, 3, 7, 0, 1, 3, 3, 3, 7, 8, 7, 7, 4, 0, 1, 4, 0, 4, 5, 8, 7, 7, 7, 5, 1, 0, 0, 0, 8, 6, 8, 8, 7, 0, 6, 0, 1, 0, 7, 8, 7, 7, 7, 0, 1, 7, 0, 0, 8, 8, 8, 8, 7, 0, 1, 0, 8, 0, 9, 8, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3067_valid : lpqSparseCertificateCheck lpqOrder10Cert3067 = true := by
  decide +kernel

theorem lpqOrder10Cert3067_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3067 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3067_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3067.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3067 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3067 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3067 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3067 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3067 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3067 lpqOrder10Cert3067_semantic_valid) s

theorem lpqOrder10Cert3067_real_primal_bound (x : Fin lpqOrder10Cert3067.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3067 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3067 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3067 lpqOrder10Cert3067_valid x h

def lpqOrder10Cert3068 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9117,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 1, 3, 1, 2, 3, 2, 0, 2, 2, 3, 3, 1, 1, 2, 1, 2, 2, 0, 2, 3, 3, 1, 1, 2, 1, 4, 2, 2, 0, 3, 3, 1, 3, 2, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 2, 1, 3, 3, 3, 2, 0, 2, 2, 1, 2, 3, 1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 1, 1, 3, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 1, 3, 1, 1, 1, 2, 2, 2, 2, 1, 0],
  parents := [0, 7, 7, 6, 8, 0, 8, 0, 5, 8, 7, 1, 6, 6, 8, 8, 1, 1, 6, 1, 7, 6, 2, 6, 8, 8, 2, 2, 6, 2, 7, 6, 6, 3, 8, 8, 3, 1, 6, 3, 5, 6, 6, 6, 4, 8, 8, 8, 4, 8, 5, 7, 7, 6, 8, 5, 8, 0, 5, 8, 7, 6, 6, 6, 8, 8, 6, 1, 6, 1, 7, 7, 7, 6, 8, 0, 1, 7, 7, 1, 5, 6, 6, 6, 8, 8, 8, 8, 8, 8, 7, 9, 9, 9, 8, 8, 1, 1, 9, 9],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3068_valid : lpqSparseCertificateCheck lpqOrder10Cert3068 = true := by
  decide +kernel

theorem lpqOrder10Cert3068_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3068 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3068_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3068.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3068 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3068 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3068 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3068 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3068 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3068 lpqOrder10Cert3068_semantic_valid) s

theorem lpqOrder10Cert3068_real_primal_bound (x : Fin lpqOrder10Cert3068.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3068 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3068 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3068 lpqOrder10Cert3068_valid x h

def lpqOrder10Cert3069 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9119,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 4, 4, 3, 1, 5, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 5, 1, 1, 1, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 8, 8, 8, 0, 1, 2, 0, 0, 8, 6, 2, 7, 7, 0, 0, 2, 2, 2, 8, 6, 7, 3, 7, 0, 0, 3, 3, 3, 8, 6, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 6, 7, 7, 7, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3069_valid : lpqSparseCertificateCheck lpqOrder10Cert3069 = true := by
  decide +kernel

theorem lpqOrder10Cert3069_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3069 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3069_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3069.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3069 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3069 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3069 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3069 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3069 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3069 lpqOrder10Cert3069_semantic_valid) s

theorem lpqOrder10Cert3069_real_primal_bound (x : Fin lpqOrder10Cert3069.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3069 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3069 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3069 lpqOrder10Cert3069_valid x h

def lpqOrder10Cert3070 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9121,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 6, 9, 0, 1, 1, 1, 1, 9, 6, 2, 6, 9, 0, 2, 2, 2, 2, 9, 6, 6, 3, 9, 0, 3, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 6, 9, 0, 6, 1, 1, 1, 9, 7, 7, 7, 9, 0, 1, 7, 1, 1, 9, 8, 8, 8, 9, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3070_valid : lpqSparseCertificateCheck lpqOrder10Cert3070 = true := by
  decide +kernel

theorem lpqOrder10Cert3070_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3070 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3070_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3070.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3070 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3070 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3070 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3070 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3070 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3070 lpqOrder10Cert3070_semantic_valid) s

theorem lpqOrder10Cert3070_real_primal_bound (x : Fin lpqOrder10Cert3070.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3070 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3070 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3070 lpqOrder10Cert3070_valid x h

def lpqOrder10Cert3071 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9123,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 6, 9, 0, 1, 1, 1, 1, 8, 6, 2, 6, 9, 0, 2, 2, 2, 2, 8, 6, 6, 3, 9, 0, 3, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 6, 9, 0, 6, 1, 1, 1, 8, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3071_valid : lpqSparseCertificateCheck lpqOrder10Cert3071 = true := by
  decide +kernel

theorem lpqOrder10Cert3071_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3071 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3071_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3071.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3071 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3071 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3071 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3071 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3071 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3071 lpqOrder10Cert3071_semantic_valid) s

theorem lpqOrder10Cert3071_real_primal_bound (x : Fin lpqOrder10Cert3071.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3071 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3071 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3071 lpqOrder10Cert3071_valid x h

end Erdos23
