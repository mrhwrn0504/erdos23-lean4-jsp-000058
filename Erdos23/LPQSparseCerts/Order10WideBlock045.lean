module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2160 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5104,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 3, 1, 2, 2, 0, 4, 2, 3, 3, 1, 3, 1, 2, 4, 4, 0, 4, 3, 5, 5, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 4, 2, 3, 3, 1, 5, 3, 4, 4, 0, 4, 2, 1, 3, 3, 1, 3, 2, 4, 4, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 9, 0, 1, 2, 0, 0, 9, 1, 9, 8, 9, 0, 1, 2, 0, 1, 9, 9, 2, 8, 9, 0, 1, 2, 0, 2, 8, 9, 9, 3, 9, 0, 1, 2, 3, 0, 9, 9, 9, 8, 4, 0, 1, 2, 0, 4, 5, 9, 9, 8, 9, 5, 1, 2, 0, 0, 9, 6, 9, 8, 9, 0, 6, 2, 0, 1, 9, 9, 7, 8, 9, 0, 1, 7, 0, 2, 8, 9, 9, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 8, 9, 0, 1, 2, 0, 9],
  demands := [(1, 3), (2, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(363, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2160_valid : lpqSparseCertificateCheck lpqOrder10Cert2160 = true := by
  decide +kernel

theorem lpqOrder10Cert2160_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2160 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2160_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2160.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2160 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2160 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2160 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2160 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2160 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2160 lpqOrder10Cert2160_semantic_valid) s

theorem lpqOrder10Cert2160_real_primal_bound (x : Fin lpqOrder10Cert2160.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2160 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2160 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2160 lpqOrder10Cert2160_valid x h

def lpqOrder10Cert2161 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5108,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 4, 1, 5, 5, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 5, 5, 3, 5, 0, 6, 6, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 5, 3, 1, 3, 3, 6, 4, 0, 4, 2, 1, 3, 3, 1, 3, 2, 4, 4, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 9, 0, 1, 2, 0, 3, 8, 1, 9, 9, 9, 0, 1, 2, 3, 1, 8, 9, 2, 9, 9, 0, 1, 2, 3, 2, 8, 9, 9, 3, 9, 0, 1, 2, 3, 3, 8, 9, 9, 9, 4, 0, 1, 2, 3, 4, 5, 9, 9, 8, 9, 5, 1, 2, 0, 3, 8, 6, 9, 9, 9, 0, 6, 2, 3, 1, 8, 9, 7, 9, 9, 0, 1, 7, 3, 2, 8, 9, 9, 8, 9, 0, 1, 2, 8, 3, 8, 9, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 1), (0, 2), (0, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (363, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2161_valid : lpqSparseCertificateCheck lpqOrder10Cert2161 = true := by
  decide +kernel

theorem lpqOrder10Cert2161_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2161 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2161_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2161.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2161 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2161 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2161 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2161 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2161 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2161 lpqOrder10Cert2161_semantic_valid) s

theorem lpqOrder10Cert2161_real_primal_bound (x : Fin lpqOrder10Cert2161.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2161 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2161 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2161 lpqOrder10Cert2161_valid x h

def lpqOrder10Cert2162 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5109,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 3, 3, 4, 4, 0, 4, 2, 1, 3, 3, 1, 3, 2, 4, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 9, 0, 1, 2, 0, 0, 9, 1, 9, 9, 9, 0, 1, 2, 0, 1, 9, 9, 2, 9, 9, 0, 1, 2, 0, 2, 8, 9, 9, 3, 9, 0, 1, 2, 3, 3, 9, 9, 9, 9, 4, 0, 1, 2, 0, 4, 5, 9, 9, 8, 9, 5, 1, 2, 0, 0, 9, 6, 9, 9, 9, 0, 6, 2, 0, 1, 9, 9, 7, 9, 9, 0, 1, 7, 0, 2, 8, 9, 9, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2162_valid : lpqSparseCertificateCheck lpqOrder10Cert2162 = true := by
  decide +kernel

theorem lpqOrder10Cert2162_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2162 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2162_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2162.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2162 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2162 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2162 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2162 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2162 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2162 lpqOrder10Cert2162_semantic_valid) s

theorem lpqOrder10Cert2162_real_primal_bound (x : Fin lpqOrder10Cert2162.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2162 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2162 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2162 lpqOrder10Cert2162_valid x h

def lpqOrder10Cert2163 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5119,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 4, 2, 3, 3, 1, 3, 1, 2, 2, 4, 0, 4, 3, 3, 5, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 5, 3, 4, 4, 0, 4, 2, 1, 1, 3, 1, 3, 2, 2, 4, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 0, 1, 2, 0, 0, 8, 1, 9, 8, 9, 0, 1, 2, 1, 1, 9, 9, 2, 8, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 0, 9, 9, 9, 8, 4, 0, 1, 2, 0, 4, 5, 8, 9, 8, 9, 5, 1, 2, 0, 0, 8, 6, 9, 8, 9, 0, 6, 2, 1, 1, 9, 9, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 8, 9, 0, 1, 2, 0, 9],
  demands := [(2, 3), (3, 4), (5, 6), (5, 7), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ))), (363, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2163_valid : lpqSparseCertificateCheck lpqOrder10Cert2163 = true := by
  decide +kernel

theorem lpqOrder10Cert2163_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2163 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2163_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2163.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2163 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2163 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2163 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2163 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2163 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2163 lpqOrder10Cert2163_semantic_valid) s

theorem lpqOrder10Cert2163_real_primal_bound (x : Fin lpqOrder10Cert2163.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2163 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2163 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2163 lpqOrder10Cert2163_valid x h

def lpqOrder10Cert2164 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5121,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 4, 2, 4, 3, 1, 5, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 5, 3, 5, 4, 0, 6, 2, 4, 3, 5, 1, 3, 3, 4, 6, 0, 4, 2, 1, 1, 3, 1, 3, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 0, 1, 2, 0, 0, 8, 1, 9, 8, 9, 0, 1, 2, 1, 0, 9, 8, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 3, 9, 8, 9, 9, 4, 0, 1, 2, 0, 4, 5, 8, 9, 8, 9, 5, 1, 2, 0, 0, 8, 6, 9, 8, 9, 0, 6, 2, 1, 0, 9, 8, 7, 9, 9, 0, 1, 7, 0, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 0, 9, 8, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(1, 2), (1, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (66, ((49 : ℚ) / (2 : ℚ))), (97, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2164_valid : lpqSparseCertificateCheck lpqOrder10Cert2164 = true := by
  decide +kernel

theorem lpqOrder10Cert2164_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2164 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2164_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2164.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2164 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2164 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2164 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2164 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2164 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2164 lpqOrder10Cert2164_semantic_valid) s

theorem lpqOrder10Cert2164_real_primal_bound (x : Fin lpqOrder10Cert2164.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2164 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2164 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2164 lpqOrder10Cert2164_valid x h

def lpqOrder10Cert2165 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5122,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 3, 3, 4, 4, 0, 4, 2, 1, 1, 3, 1, 3, 2, 2, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 0, 1, 2, 0, 0, 8, 1, 9, 8, 9, 0, 1, 2, 1, 1, 9, 9, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 3, 9, 9, 9, 9, 4, 0, 1, 2, 0, 4, 5, 8, 9, 8, 9, 5, 1, 2, 0, 0, 8, 6, 9, 8, 9, 0, 6, 2, 1, 1, 9, 9, 7, 9, 9, 0, 1, 7, 0, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2165_valid : lpqSparseCertificateCheck lpqOrder10Cert2165 = true := by
  decide +kernel

theorem lpqOrder10Cert2165_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2165 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2165_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2165.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2165 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2165 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2165 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2165 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2165 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2165 lpqOrder10Cert2165_semantic_valid) s

theorem lpqOrder10Cert2165_real_primal_bound (x : Fin lpqOrder10Cert2165.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2165 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2165 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2165 lpqOrder10Cert2165_valid x h

def lpqOrder10Cert2166 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5125,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 1, 3, 4, 1, 2, 2, 0, 5, 2, 5, 3, 1, 6, 1, 4, 3, 5, 0, 5, 2, 2, 6, 1, 4, 1, 2, 2, 5, 0, 5, 3, 3, 6, 1, 4, 3, 5, 2, 5, 0, 2, 6, 3, 4, 1, 1, 3, 2, 3, 2, 0, 4, 3, 2, 1, 3, 1, 6, 3, 6, 4, 0, 7, 2, 5, 4, 6, 1, 6, 3, 3, 7, 0, 5, 2, 1, 1, 4, 1, 4, 2, 2, 5, 0, 3, 2, 4, 1, 4, 1, 1, 5, 2, 3, 0],
  parents := [0, 8, 9, 8, 9, 0, 1, 2, 0, 5, 8, 1, 9, 8, 9, 0, 1, 2, 1, 5, 5, 8, 2, 8, 9, 9, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 5, 5, 8, 9, 8, 4, 9, 1, 2, 0, 4, 5, 8, 9, 8, 9, 5, 1, 2, 0, 5, 8, 6, 9, 8, 9, 0, 6, 2, 1, 5, 5, 8, 7, 8, 9, 9, 1, 7, 0, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 5, 5, 8, 9, 8, 9, 9, 1, 2, 0, 9],
  demands := [(0, 7), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 6), (4, 8), (5, 6)],
  weights := [25, 49, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(346, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2166_valid : lpqSparseCertificateCheck lpqOrder10Cert2166 = true := by
  decide +kernel

theorem lpqOrder10Cert2166_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2166 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2166_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2166.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2166 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2166 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2166 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2166 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2166 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2166 lpqOrder10Cert2166_semantic_valid) s

theorem lpqOrder10Cert2166_real_primal_bound (x : Fin lpqOrder10Cert2166.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2166 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2166 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2166 lpqOrder10Cert2166_valid x h

def lpqOrder10Cert2167 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5134,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 1, 3, 4, 1, 2, 2, 0, 3, 2, 3, 3, 1, 4, 1, 2, 3, 3, 0, 5, 2, 2, 2, 1, 4, 1, 2, 2, 5, 0, 5, 3, 3, 6, 1, 4, 3, 3, 2, 5, 0, 2, 2, 3, 4, 1, 1, 3, 2, 3, 2, 0, 2, 3, 2, 1, 3, 1, 2, 3, 2, 2, 0, 3, 2, 1, 4, 4, 1, 6, 3, 3, 3, 0, 5, 2, 1, 1, 4, 1, 4, 2, 2, 5, 0, 3, 2, 2, 1, 4, 1, 1, 1, 2, 3, 0],
  parents := [0, 8, 9, 8, 9, 0, 9, 2, 0, 5, 8, 1, 9, 8, 9, 9, 1, 2, 1, 6, 5, 6, 2, 8, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 5, 5, 6, 9, 8, 4, 9, 9, 2, 0, 4, 5, 8, 9, 8, 9, 5, 9, 2, 0, 5, 8, 6, 9, 8, 9, 9, 6, 2, 1, 6, 5, 6, 7, 8, 9, 9, 9, 7, 0, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 5, 5, 6, 9, 8, 9, 9, 9, 2, 0, 9],
  demands := [(0, 7), (1, 7), (2, 8), (3, 7), (3, 9), (4, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(330, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2167_valid : lpqSparseCertificateCheck lpqOrder10Cert2167 = true := by
  decide +kernel

theorem lpqOrder10Cert2167_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2167 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2167_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2167.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2167 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2167 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2167 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2167 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2167 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2167 lpqOrder10Cert2167_semantic_valid) s

theorem lpqOrder10Cert2167_real_primal_bound (x : Fin lpqOrder10Cert2167.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2167 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2167 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2167 lpqOrder10Cert2167_valid x h

def lpqOrder10Cert2168 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5137,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 1, 3, 4, 1, 2, 2, 0, 3, 2, 3, 3, 1, 4, 1, 2, 3, 3, 0, 3, 2, 2, 4, 1, 2, 1, 2, 2, 3, 0, 3, 3, 3, 4, 1, 2, 3, 3, 2, 3, 0, 2, 4, 3, 2, 1, 1, 3, 2, 3, 2, 0, 4, 3, 2, 1, 3, 1, 4, 3, 4, 4, 0, 5, 2, 3, 4, 4, 1, 4, 3, 3, 5, 0, 3, 2, 1, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 2, 1, 2, 1, 1, 3, 2, 1, 0],
  parents := [0, 8, 9, 8, 9, 0, 1, 2, 0, 5, 8, 1, 9, 8, 9, 0, 1, 2, 1, 8, 5, 8, 2, 8, 9, 9, 1, 2, 9, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 8, 5, 8, 9, 8, 4, 9, 1, 2, 9, 4, 5, 8, 9, 8, 9, 5, 1, 2, 0, 5, 8, 6, 9, 8, 9, 0, 6, 2, 1, 8, 5, 8, 7, 8, 9, 9, 1, 7, 9, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 8, 5, 8, 9, 8, 9, 9, 1, 2, 9, 9],
  demands := [(0, 7), (1, 7), (2, 6), (3, 7), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(96, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2168_valid : lpqSparseCertificateCheck lpqOrder10Cert2168 = true := by
  decide +kernel

theorem lpqOrder10Cert2168_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2168 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2168_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2168.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2168 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2168 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2168 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2168 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2168 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2168 lpqOrder10Cert2168_semantic_valid) s

theorem lpqOrder10Cert2168_real_primal_bound (x : Fin lpqOrder10Cert2168.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2168 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2168 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2168 lpqOrder10Cert2168_valid x h

def lpqOrder10Cert2169 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5140,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 3, 1, 3, 4, 1, 2, 2, 0, 3, 2, 3, 3, 1, 4, 1, 2, 3, 3, 0, 3, 2, 2, 2, 1, 2, 1, 2, 2, 3, 0, 3, 3, 3, 4, 1, 2, 3, 3, 2, 3, 0, 2, 2, 3, 2, 1, 1, 3, 2, 3, 2, 0, 2, 3, 2, 1, 3, 1, 2, 3, 2, 2, 0, 3, 2, 1, 4, 4, 1, 4, 3, 3, 3, 0, 3, 2, 1, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 2, 1, 2, 1, 1, 1, 2, 1, 0],
  parents := [0, 8, 9, 8, 9, 0, 9, 2, 0, 5, 8, 1, 9, 8, 9, 9, 1, 2, 1, 6, 5, 6, 2, 8, 9, 9, 9, 2, 9, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 8, 5, 6, 9, 8, 4, 9, 9, 2, 9, 4, 5, 8, 9, 8, 9, 5, 9, 2, 0, 5, 8, 6, 9, 8, 9, 9, 6, 2, 1, 6, 5, 6, 7, 8, 9, 9, 9, 7, 9, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 8, 5, 6, 9, 8, 9, 9, 9, 2, 9, 9],
  demands := [(0, 7), (1, 7), (3, 7)],
  weights := [25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2169_valid : lpqSparseCertificateCheck lpqOrder10Cert2169 = true := by
  decide +kernel

theorem lpqOrder10Cert2169_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2169 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2169_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2169.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2169 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2169 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2169 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2169 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2169 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2169 lpqOrder10Cert2169_semantic_valid) s

theorem lpqOrder10Cert2169_real_primal_bound (x : Fin lpqOrder10Cert2169.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2169 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2169 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2169 lpqOrder10Cert2169_valid x h

def lpqOrder10Cert2170 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5142,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 3, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 2, 3, 0, 9, 9, 9, 8, 4, 0, 1, 2, 0, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 1, 8, 8, 7, 8, 9, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 8, 9, 0, 1, 2, 0, 9],
  demands := [(3, 4), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (36, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2170_valid : lpqSparseCertificateCheck lpqOrder10Cert2170 = true := by
  decide +kernel

theorem lpqOrder10Cert2170_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2170 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2170_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2170.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2170 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2170 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2170 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2170 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2170 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2170 lpqOrder10Cert2170_semantic_valid) s

theorem lpqOrder10Cert2170_real_primal_bound (x : Fin lpqOrder10Cert2170.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2170 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2170 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2170 lpqOrder10Cert2170_valid x h

def lpqOrder10Cert2171 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5143,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 3, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 2, 3, 3, 9, 9, 9, 9, 4, 0, 1, 2, 0, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 1, 8, 8, 7, 8, 9, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2171_valid : lpqSparseCertificateCheck lpqOrder10Cert2171 = true := by
  decide +kernel

theorem lpqOrder10Cert2171_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2171 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2171_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2171.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2171 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2171 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2171 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2171 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2171 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2171 lpqOrder10Cert2171_semantic_valid) s

theorem lpqOrder10Cert2171_real_primal_bound (x : Fin lpqOrder10Cert2171.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2171 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2171 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2171 lpqOrder10Cert2171_valid x h

def lpqOrder10Cert2172 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5151,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 8, 8, 9, 0, 9, 9, 0, 5, 8, 1, 8, 8, 9, 9, 1, 9, 1, 6, 8, 8, 2, 8, 9, 9, 9, 2, 2, 7, 8, 8, 8, 3, 9, 0, 1, 2, 3, 5, 5, 6, 7, 8, 4, 9, 9, 9, 0, 4, 5, 8, 8, 8, 9, 5, 9, 9, 0, 5, 8, 6, 8, 8, 9, 9, 6, 9, 1, 6, 8, 8, 7, 8, 9, 9, 9, 7, 2, 7, 8, 8, 8, 8, 9, 0, 1, 2, 8, 5, 5, 6, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2172_valid : lpqSparseCertificateCheck lpqOrder10Cert2172 = true := by
  decide +kernel

theorem lpqOrder10Cert2172_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2172 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2172_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2172.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2172 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2172 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2172 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2172 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2172 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2172 lpqOrder10Cert2172_semantic_valid) s

theorem lpqOrder10Cert2172_real_primal_bound (x : Fin lpqOrder10Cert2172.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2172 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2172 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2172 lpqOrder10Cert2172_valid x h

def lpqOrder10Cert2173 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5153,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 8, 9, 0, 9, 9, 0, 5, 8, 1, 8, 8, 9, 9, 1, 9, 1, 6, 8, 8, 2, 8, 9, 9, 9, 2, 2, 7, 8, 8, 8, 3, 9, 0, 1, 2, 3, 8, 5, 6, 7, 8, 4, 9, 9, 9, 9, 4, 5, 8, 8, 8, 9, 5, 9, 9, 0, 5, 8, 6, 8, 8, 9, 9, 6, 9, 1, 6, 8, 8, 7, 8, 9, 9, 9, 7, 2, 7, 8, 8, 8, 8, 9, 0, 1, 2, 8, 8, 5, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2173_valid : lpqSparseCertificateCheck lpqOrder10Cert2173 = true := by
  decide +kernel

theorem lpqOrder10Cert2173_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2173 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2173_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2173.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2173 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2173 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2173 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2173 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2173 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2173 lpqOrder10Cert2173_semantic_valid) s

theorem lpqOrder10Cert2173_real_primal_bound (x : Fin lpqOrder10Cert2173.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2173 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2173 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2173 lpqOrder10Cert2173_valid x h

def lpqOrder10Cert2174 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5158,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0, 5, 5, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 3, 3, 1, 3, 5, 4, 4, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 3, 8, 1, 8, 8, 9, 0, 1, 2, 1, 3, 8, 8, 2, 8, 9, 0, 1, 2, 2, 3, 8, 8, 8, 3, 9, 0, 1, 2, 3, 3, 8, 8, 8, 9, 4, 0, 1, 2, 3, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 3, 8, 6, 8, 8, 9, 0, 6, 2, 1, 3, 8, 8, 7, 8, 9, 0, 1, 7, 2, 3, 8, 8, 8, 8, 9, 0, 1, 2, 8, 3, 8, 8, 8, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2174_valid : lpqSparseCertificateCheck lpqOrder10Cert2174 = true := by
  decide +kernel

theorem lpqOrder10Cert2174_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2174 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2174_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2174.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2174 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2174 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2174 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2174 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2174 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2174 lpqOrder10Cert2174_semantic_valid) s

theorem lpqOrder10Cert2174_real_primal_bound (x : Fin lpqOrder10Cert2174.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2174 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2174 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2174 lpqOrder10Cert2174_valid x h

def lpqOrder10Cert2175 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5162,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 3, 3, 4, 4, 0, 4, 2, 3, 3, 3, 1, 1, 4, 4, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 2, 3, 0, 9, 1, 9, 9, 9, 0, 1, 2, 3, 1, 9, 9, 2, 9, 9, 0, 1, 2, 3, 2, 9, 9, 9, 3, 8, 0, 1, 2, 3, 3, 9, 9, 9, 8, 4, 0, 1, 2, 4, 4, 5, 9, 9, 9, 9, 5, 1, 2, 3, 0, 9, 6, 9, 9, 9, 0, 6, 2, 3, 1, 9, 9, 7, 9, 9, 0, 1, 7, 3, 2, 9, 9, 9, 8, 8, 0, 1, 2, 8, 3, 9, 9, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (128, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2175_valid : lpqSparseCertificateCheck lpqOrder10Cert2175 = true := by
  decide +kernel

theorem lpqOrder10Cert2175_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2175 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2175_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2175.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2175 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2175 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2175 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2175 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2175 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2175 lpqOrder10Cert2175_semantic_valid) s

theorem lpqOrder10Cert2175_real_primal_bound (x : Fin lpqOrder10Cert2175.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2175 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2175 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2175 lpqOrder10Cert2175_valid x h

def lpqOrder10Cert2176 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5164,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 3, 1, 2, 2, 0, 2, 3, 3, 3, 1, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 2, 3, 3, 3, 0, 2, 4, 4, 4, 2, 1, 3, 3, 3, 2, 0, 4, 4, 4, 2, 1, 1, 3, 3, 4, 4, 0, 4, 4, 2, 3, 3, 1, 3, 4, 4, 4, 0, 4, 2, 3, 3, 3, 1, 4, 4, 4, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 3, 3, 3, 1, 0],
  parents := [0, 8, 8, 9, 9, 0, 1, 2, 0, 8, 8, 1, 8, 9, 9, 0, 1, 2, 1, 8, 8, 8, 2, 9, 9, 0, 1, 2, 2, 8, 8, 8, 8, 3, 9, 0, 1, 2, 9, 3, 8, 8, 8, 9, 4, 0, 1, 2, 9, 4, 5, 8, 8, 9, 9, 5, 1, 2, 0, 8, 8, 6, 8, 9, 9, 0, 6, 2, 1, 8, 8, 8, 7, 9, 9, 0, 1, 7, 2, 8, 8, 8, 8, 9, 9, 0, 1, 2, 8, 8, 8, 8, 8, 9, 9, 0, 1, 2, 9, 9],
  demands := [(3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2176_valid : lpqSparseCertificateCheck lpqOrder10Cert2176 = true := by
  decide +kernel

theorem lpqOrder10Cert2176_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2176 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2176_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2176.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2176 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2176 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2176 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2176 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2176 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2176 lpqOrder10Cert2176_semantic_valid) s

theorem lpqOrder10Cert2176_real_primal_bound (x : Fin lpqOrder10Cert2176.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2176 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2176 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2176 lpqOrder10Cert2176_valid x h

def lpqOrder10Cert2177 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5165,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 1, 3, 5, 1, 3, 2, 0, 4, 2, 4, 3, 1, 5, 1, 3, 4, 4, 0, 2, 2, 5, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 5, 3, 5, 0, 4, 6, 2, 4, 3, 1, 5, 3, 5, 4, 0, 6, 2, 4, 5, 5, 1, 3, 3, 6, 6, 0, 4, 2, 1, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 0, 1, 2, 0, 3, 8, 1, 9, 8, 9, 0, 1, 2, 1, 3, 8, 8, 2, 9, 9, 0, 1, 2, 3, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 3, 8, 8, 9, 9, 4, 0, 1, 2, 3, 4, 5, 8, 9, 8, 9, 5, 1, 2, 0, 3, 8, 6, 9, 8, 9, 0, 6, 2, 1, 3, 8, 8, 7, 9, 9, 0, 1, 7, 3, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 3, 8, 8, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 2), (0, 4), (1, 2), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (330, ((73 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2177_valid : lpqSparseCertificateCheck lpqOrder10Cert2177 = true := by
  decide +kernel

theorem lpqOrder10Cert2177_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2177 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2177_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2177.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2177 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2177 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2177 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2177 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2177 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2177 lpqOrder10Cert2177_semantic_valid) s

theorem lpqOrder10Cert2177_real_primal_bound (x : Fin lpqOrder10Cert2177.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2177 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2177 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2177 lpqOrder10Cert2177_valid x h

def lpqOrder10Cert2178 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5166,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 5, 5, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 3, 3, 1, 3, 5, 4, 4, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 0, 8, 8, 2, 8, 9, 0, 1, 2, 2, 0, 8, 8, 8, 3, 9, 0, 1, 2, 3, 3, 9, 8, 8, 9, 4, 0, 1, 2, 0, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 0, 8, 8, 7, 8, 9, 0, 1, 7, 2, 0, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 8, 8, 9, 9, 0, 1, 2, 0, 9],
  demands := [(1, 4), (2, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (99, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2178_valid : lpqSparseCertificateCheck lpqOrder10Cert2178 = true := by
  decide +kernel

theorem lpqOrder10Cert2178_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2178 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2178_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2178.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2178 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2178 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2178 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2178 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2178 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2178 lpqOrder10Cert2178_semantic_valid) s

theorem lpqOrder10Cert2178_real_primal_bound (x : Fin lpqOrder10Cert2178.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2178 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2178 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2178 lpqOrder10Cert2178_valid x h

def lpqOrder10Cert2179 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5169,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 5, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 5, 3, 3, 0, 6, 6, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 5, 3, 1, 3, 3, 6, 4, 0, 4, 2, 1, 3, 3, 1, 1, 2, 4, 4, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 0, 1, 2, 0, 3, 8, 1, 9, 9, 9, 0, 1, 2, 3, 1, 8, 9, 2, 9, 9, 0, 1, 2, 3, 2, 8, 9, 9, 3, 8, 0, 1, 2, 3, 3, 8, 9, 9, 8, 4, 0, 1, 2, 4, 4, 5, 9, 9, 8, 8, 5, 1, 2, 0, 3, 8, 6, 9, 9, 9, 0, 6, 2, 3, 1, 8, 9, 7, 9, 9, 0, 1, 7, 3, 2, 8, 9, 9, 8, 8, 0, 1, 2, 8, 3, 8, 9, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((23 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (355, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2179_valid : lpqSparseCertificateCheck lpqOrder10Cert2179 = true := by
  decide +kernel

theorem lpqOrder10Cert2179_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2179 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2179_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2179.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2179 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2179 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2179 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2179 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2179 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2179 lpqOrder10Cert2179_semantic_valid) s

theorem lpqOrder10Cert2179_real_primal_bound (x : Fin lpqOrder10Cert2179.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2179 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2179 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2179 lpqOrder10Cert2179_valid x h

def lpqOrder10Cert2180 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5170,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 3, 3, 4, 4, 0, 4, 2, 1, 3, 3, 1, 1, 2, 4, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 0, 1, 2, 0, 0, 9, 1, 9, 9, 9, 0, 1, 2, 0, 1, 9, 9, 2, 9, 9, 0, 1, 2, 0, 2, 8, 9, 9, 3, 8, 0, 1, 2, 3, 3, 8, 9, 9, 8, 4, 0, 1, 2, 4, 4, 5, 9, 9, 8, 8, 5, 1, 2, 0, 0, 9, 6, 9, 9, 9, 0, 6, 2, 0, 1, 9, 9, 7, 9, 9, 0, 1, 7, 0, 2, 8, 9, 9, 8, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2180_valid : lpqSparseCertificateCheck lpqOrder10Cert2180 = true := by
  decide +kernel

theorem lpqOrder10Cert2180_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2180 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2180_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2180.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2180 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2180 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2180 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2180 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2180 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2180 lpqOrder10Cert2180_semantic_valid) s

theorem lpqOrder10Cert2180_real_primal_bound (x : Fin lpqOrder10Cert2180.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2180 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2180 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2180 lpqOrder10Cert2180_valid x h

def lpqOrder10Cert2181 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5171,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 6, 6, 4, 3, 1, 5, 3, 4, 2, 6, 0, 2, 6, 3, 5, 1, 5, 4, 2, 6, 2, 0, 6, 3, 5, 1, 5, 2, 4, 4, 6, 6, 0, 3, 3, 5, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 5, 5, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 5, 2, 4, 0, 4, 1, 3, 3, 5, 5, 1, 2, 2, 4, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 8, 8, 9, 0, 2, 1, 0, 6, 8, 7, 3, 8, 9, 1, 0, 3, 0, 6, 8, 7, 8, 4, 9, 1, 0, 4, 0, 9, 6, 7, 8, 8, 5, 0, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 0, 7, 6, 7, 8, 8, 9, 0, 7, 1, 0, 6, 8, 7, 8, 8, 9, 1, 0, 8, 0, 9, 6, 7, 8, 8, 9, 0, 0, 1, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 49, 49, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (141, ((73 : ℚ) / (2 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2181_valid : lpqSparseCertificateCheck lpqOrder10Cert2181 = true := by
  decide +kernel

theorem lpqOrder10Cert2181_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2181 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2181_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2181.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2181 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2181 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2181 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2181 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2181 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2181 lpqOrder10Cert2181_semantic_valid) s

theorem lpqOrder10Cert2181_real_primal_bound (x : Fin lpqOrder10Cert2181.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2181 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2181 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2181 lpqOrder10Cert2181_valid x h

def lpqOrder10Cert2182 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5177,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 0, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 6, 7, 8, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (18, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2182_valid : lpqSparseCertificateCheck lpqOrder10Cert2182 = true := by
  decide +kernel

theorem lpqOrder10Cert2182_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2182 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2182_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2182.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2182 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2182 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2182 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2182 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2182 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2182 lpqOrder10Cert2182_semantic_valid) s

theorem lpqOrder10Cert2182_real_primal_bound (x : Fin lpqOrder10Cert2182.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2182 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2182 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2182 lpqOrder10Cert2182_valid x h

def lpqOrder10Cert2183 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5178,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 5, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 3, 5, 4, 4, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 8, 9, 0, 1, 2, 2, 0, 8, 8, 8, 3, 9, 0, 1, 2, 3, 3, 9, 9, 8, 9, 4, 0, 1, 2, 0, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 1, 8, 8, 7, 8, 9, 0, 1, 7, 2, 0, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 9, 8, 9, 9, 0, 1, 2, 0, 9],
  demands := [(2, 4), (5, 6), (5, 7), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2183_valid : lpqSparseCertificateCheck lpqOrder10Cert2183 = true := by
  decide +kernel

theorem lpqOrder10Cert2183_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2183 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2183_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2183.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2183 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2183 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2183 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2183 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2183 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2183 lpqOrder10Cert2183_semantic_valid) s

theorem lpqOrder10Cert2183_real_primal_bound (x : Fin lpqOrder10Cert2183.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2183 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2183 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2183 lpqOrder10Cert2183_valid x h

def lpqOrder10Cert2184 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5180,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 4, 2, 2, 3, 1, 5, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 5, 3, 3, 4, 0, 6, 2, 4, 3, 5, 1, 3, 3, 4, 6, 0, 4, 2, 1, 1, 3, 1, 1, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 2, 0, 0, 8, 1, 9, 8, 8, 0, 1, 2, 1, 0, 9, 8, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 2, 3, 3, 8, 8, 9, 8, 4, 0, 1, 2, 4, 4, 5, 8, 9, 8, 8, 5, 1, 2, 0, 0, 8, 6, 9, 8, 8, 0, 6, 2, 1, 0, 9, 8, 7, 9, 9, 0, 1, 7, 0, 2, 8, 8, 9, 8, 8, 0, 1, 2, 8, 0, 9, 8, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(1, 2), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2184_valid : lpqSparseCertificateCheck lpqOrder10Cert2184 = true := by
  decide +kernel

theorem lpqOrder10Cert2184_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2184 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2184_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2184.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2184 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2184 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2184 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2184 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2184 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2184 lpqOrder10Cert2184_semantic_valid) s

theorem lpqOrder10Cert2184_real_primal_bound (x : Fin lpqOrder10Cert2184.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2184 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2184 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2184 lpqOrder10Cert2184_valid x h

def lpqOrder10Cert2185 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5181,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 3, 3, 4, 4, 0, 4, 2, 1, 1, 3, 1, 1, 2, 2, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 2, 0, 0, 8, 1, 9, 8, 8, 0, 1, 2, 1, 1, 9, 9, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 2, 3, 3, 8, 8, 9, 8, 4, 0, 1, 2, 4, 4, 5, 8, 9, 8, 8, 5, 1, 2, 0, 0, 8, 6, 9, 8, 8, 0, 6, 2, 1, 1, 9, 9, 7, 9, 9, 0, 1, 7, 0, 2, 8, 8, 9, 8, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2185_valid : lpqSparseCertificateCheck lpqOrder10Cert2185 = true := by
  decide +kernel

theorem lpqOrder10Cert2185_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2185 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2185_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2185.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2185 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2185 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2185 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2185 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2185 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2185 lpqOrder10Cert2185_semantic_valid) s

theorem lpqOrder10Cert2185_real_primal_bound (x : Fin lpqOrder10Cert2185.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2185 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2185 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2185 lpqOrder10Cert2185_valid x h

def lpqOrder10Cert2186 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5189,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 3, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 2, 0, 0, 8, 1, 8, 8, 8, 0, 1, 2, 1, 1, 8, 8, 2, 8, 8, 0, 1, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 2, 3, 3, 8, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 8, 8, 8, 5, 1, 2, 0, 0, 8, 6, 8, 8, 8, 0, 6, 2, 1, 1, 8, 8, 7, 8, 8, 0, 1, 7, 2, 2, 8, 8, 8, 8, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2186_valid : lpqSparseCertificateCheck lpqOrder10Cert2186 = true := by
  decide +kernel

theorem lpqOrder10Cert2186_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2186 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2186_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2186.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2186 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2186 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2186 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2186 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2186 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2186 lpqOrder10Cert2186_semantic_valid) s

theorem lpqOrder10Cert2186_real_primal_bound (x : Fin lpqOrder10Cert2186.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2186 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2186 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2186 lpqOrder10Cert2186_valid x h

def lpqOrder10Cert2187 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5193,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 4, 3, 3, 2, 1, 3, 2, 1, 2, 4, 0, 3, 3, 4, 3, 1, 2, 3, 3, 3, 3, 0, 2, 5, 2, 2, 1, 4, 3, 3, 3, 2, 0, 5, 2, 2, 1, 4, 2, 2, 4, 5, 5, 0, 3, 3, 4, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 3, 1, 2, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 1, 4, 1, 1, 0, 3, 1, 1, 3, 4, 4, 1, 2, 2, 3, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 0, 6, 1, 7, 8, 8, 9, 1, 0, 6, 1, 7, 6, 2, 8, 8, 9, 0, 2, 7, 0, 6, 6, 7, 3, 8, 9, 8, 8, 3, 0, 6, 6, 7, 8, 4, 9, 8, 8, 4, 0, 9, 9, 7, 8, 8, 5, 0, 0, 6, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 0, 7, 6, 7, 8, 8, 9, 0, 7, 7, 0, 6, 6, 7, 8, 8, 9, 8, 8, 8, 0, 9, 9, 7, 8, 8, 9, 0, 0, 6, 9],
  demands := [(1, 2), (2, 5), (3, 9), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(206, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2187_valid : lpqSparseCertificateCheck lpqOrder10Cert2187 = true := by
  decide +kernel

theorem lpqOrder10Cert2187_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2187 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2187_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2187.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2187 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2187 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2187 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2187 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2187 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2187 lpqOrder10Cert2187_semantic_valid) s

theorem lpqOrder10Cert2187_real_primal_bound (x : Fin lpqOrder10Cert2187.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2187 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2187 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2187 lpqOrder10Cert2187_valid x h

def lpqOrder10Cert2188 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5194,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 4, 3, 3, 2, 1, 3, 2, 1, 2, 4, 0, 3, 3, 4, 3, 1, 2, 3, 3, 3, 3, 0, 2, 3, 2, 2, 1, 2, 3, 3, 3, 2, 0, 3, 2, 2, 1, 2, 2, 2, 4, 3, 3, 0, 3, 3, 2, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 3, 1, 2, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 0, 1, 1, 1, 3, 2, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 0, 6, 1, 7, 8, 8, 9, 1, 0, 6, 1, 7, 6, 2, 8, 8, 9, 0, 2, 7, 0, 6, 6, 7, 3, 8, 9, 8, 8, 3, 8, 6, 6, 7, 8, 4, 9, 8, 8, 4, 8, 9, 9, 7, 8, 8, 5, 0, 0, 9, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 0, 7, 6, 7, 8, 8, 9, 0, 7, 7, 0, 6, 6, 7, 8, 8, 9, 8, 8, 8, 8, 9, 9, 7, 8, 8, 9, 0, 0, 9, 9],
  demands := [(1, 2), (2, 5)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2188_valid : lpqSparseCertificateCheck lpqOrder10Cert2188 = true := by
  decide +kernel

theorem lpqOrder10Cert2188_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2188 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2188_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2188.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2188 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2188 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2188 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2188 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2188 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2188 lpqOrder10Cert2188_semantic_valid) s

theorem lpqOrder10Cert2188_real_primal_bound (x : Fin lpqOrder10Cert2188.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2188 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2188 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2188 lpqOrder10Cert2188_valid x h

def lpqOrder10Cert2189 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5204,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 4, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 2, 3, 5, 1, 3, 4, 2, 4, 2, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 5, 2, 0, 4, 2, 3, 1, 3, 1, 1, 1, 2, 4, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 8, 0, 0, 1, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 0, 7, 6, 2, 9, 8, 8, 0, 2, 3, 2, 9, 8, 9, 3, 8, 8, 1, 0, 3, 3, 6, 8, 9, 8, 4, 8, 1, 0, 4, 3, 6, 8, 9, 8, 8, 5, 1, 0, 5, 3, 6, 6, 7, 9, 8, 8, 6, 0, 1, 0, 7, 6, 7, 9, 8, 8, 0, 7, 1, 0, 6, 8, 9, 8, 8, 8, 1, 0, 8, 3, 9, 6, 9, 9, 8, 8, 0, 0, 3, 9],
  demands := [(0, 4), (0, 5), (1, 2), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(153, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2189_valid : lpqSparseCertificateCheck lpqOrder10Cert2189 = true := by
  decide +kernel

theorem lpqOrder10Cert2189_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2189 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2189_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2189.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2189 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2189 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2189 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2189 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2189 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2189 lpqOrder10Cert2189_semantic_valid) s

theorem lpqOrder10Cert2189_real_primal_bound (x : Fin lpqOrder10Cert2189.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2189 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2189 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2189 lpqOrder10Cert2189_valid x h

def lpqOrder10Cert2190 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5209,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 6, 6, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 4, 2, 6, 2, 0, 2, 3, 5, 1, 3, 4, 2, 6, 2, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 5, 2, 0, 4, 2, 3, 1, 5, 1, 1, 1, 2, 4, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 8, 0, 0, 1, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 1, 7, 6, 2, 9, 8, 8, 0, 2, 1, 0, 9, 8, 7, 3, 8, 8, 1, 0, 3, 3, 6, 8, 7, 8, 4, 8, 1, 0, 4, 1, 6, 8, 7, 8, 8, 5, 1, 0, 5, 1, 6, 6, 7, 9, 8, 8, 6, 0, 1, 0, 7, 6, 7, 9, 8, 8, 0, 7, 1, 0, 6, 8, 7, 8, 8, 8, 1, 0, 8, 1, 9, 9, 7, 9, 8, 8, 0, 0, 1, 9],
  demands := [(0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2190_valid : lpqSparseCertificateCheck lpqOrder10Cert2190 = true := by
  decide +kernel

theorem lpqOrder10Cert2190_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2190 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2190_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2190.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2190 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2190 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2190 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2190 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2190 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2190 lpqOrder10Cert2190_semantic_valid) s

theorem lpqOrder10Cert2190_real_primal_bound (x : Fin lpqOrder10Cert2190.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2190 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2190 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2190 lpqOrder10Cert2190_valid x h

def lpqOrder10Cert2191 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5211,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 4, 3, 3, 1, 3, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 6, 8, 8, 3, 8, 9, 1, 2, 3, 1, 6, 8, 8, 8, 4, 9, 1, 2, 4, 1, 9, 9, 7, 8, 8, 5, 0, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 0, 7, 6, 7, 8, 8, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 7, 8, 8, 9, 0, 0, 1, 9],
  demands := [(0, 3), (0, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(142, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2191_valid : lpqSparseCertificateCheck lpqOrder10Cert2191 = true := by
  decide +kernel

theorem lpqOrder10Cert2191_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2191 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2191_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2191.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2191 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2191 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2191 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2191 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2191 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2191 lpqOrder10Cert2191_semantic_valid) s

theorem lpqOrder10Cert2191_real_primal_bound (x : Fin lpqOrder10Cert2191.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2191 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2191 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2191 lpqOrder10Cert2191_valid x h

def lpqOrder10Cert2192 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5213,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 3, 4, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 8, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 8, 8, 8, 0, 2, 2, 0, 9, 8, 8, 3, 8, 8, 1, 2, 3, 3, 6, 8, 8, 8, 4, 8, 1, 2, 4, 1, 6, 8, 8, 8, 8, 5, 1, 2, 5, 1, 6, 6, 7, 9, 8, 8, 6, 0, 1, 0, 7, 6, 7, 9, 8, 8, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 1, 9, 9, 7, 9, 8, 8, 0, 0, 1, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2192_valid : lpqSparseCertificateCheck lpqOrder10Cert2192 = true := by
  decide +kernel

theorem lpqOrder10Cert2192_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2192 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2192_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2192.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2192 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2192 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2192 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2192 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2192 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2192 lpqOrder10Cert2192_semantic_valid) s

theorem lpqOrder10Cert2192_real_primal_bound (x : Fin lpqOrder10Cert2192.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2192 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2192 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2192 lpqOrder10Cert2192_valid x h

def lpqOrder10Cert2193 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5214,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 4, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 0, 7, 6, 2, 9, 8, 8, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 0, 8, 8, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 2), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2193_valid : lpqSparseCertificateCheck lpqOrder10Cert2193 = true := by
  decide +kernel

theorem lpqOrder10Cert2193_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2193 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2193_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2193.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2193 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2193 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2193 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2193 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2193 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2193 lpqOrder10Cert2193_semantic_valid) s

theorem lpqOrder10Cert2193_real_primal_bound (x : Fin lpqOrder10Cert2193.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2193 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2193 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2193 lpqOrder10Cert2193_valid x h

def lpqOrder10Cert2194 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5215,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 1, 7, 6, 2, 8, 8, 8, 0, 2, 0, 0, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 0, 8, 8, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2194_valid : lpqSparseCertificateCheck lpqOrder10Cert2194 = true := by
  decide +kernel

theorem lpqOrder10Cert2194_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2194 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2194_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2194.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2194 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2194 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2194 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2194 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2194 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2194 lpqOrder10Cert2194_semantic_valid) s

theorem lpqOrder10Cert2194_real_primal_bound (x : Fin lpqOrder10Cert2194.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2194 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2194 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2194 lpqOrder10Cert2194_valid x h

def lpqOrder10Cert2195 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5216,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 7, 8, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 8, 8, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2195_valid : lpqSparseCertificateCheck lpqOrder10Cert2195 = true := by
  decide +kernel

theorem lpqOrder10Cert2195_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2195 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2195_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2195.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2195 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2195 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2195 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2195 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2195 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2195 lpqOrder10Cert2195_semantic_valid) s

theorem lpqOrder10Cert2195_real_primal_bound (x : Fin lpqOrder10Cert2195.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2195 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2195 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2195 lpqOrder10Cert2195_valid x h

def lpqOrder10Cert2196 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5219,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 8, 8, 8, 0, 2, 2, 0, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 0, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 8, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2196_valid : lpqSparseCertificateCheck lpqOrder10Cert2196 = true := by
  decide +kernel

theorem lpqOrder10Cert2196_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2196 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2196_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2196.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2196 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2196 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2196 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2196 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2196 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2196 lpqOrder10Cert2196_semantic_valid) s

theorem lpqOrder10Cert2196_real_primal_bound (x : Fin lpqOrder10Cert2196.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2196 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2196 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2196 lpqOrder10Cert2196_valid x h

def lpqOrder10Cert2197 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5223,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 4, 2, 4, 3, 1, 5, 1, 3, 2, 4, 0, 4, 2, 3, 5, 1, 3, 1, 2, 2, 4, 0, 4, 3, 3, 5, 1, 3, 2, 4, 2, 4, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 5, 3, 5, 4, 0, 6, 2, 4, 3, 5, 1, 5, 3, 4, 6, 0, 4, 2, 1, 1, 3, 1, 3, 2, 2, 4, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 9, 8, 9, 0, 1, 2, 0, 0, 8, 1, 9, 8, 9, 0, 1, 2, 1, 0, 9, 8, 2, 8, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 2, 3, 0, 9, 8, 9, 8, 4, 0, 1, 2, 0, 4, 5, 8, 9, 8, 9, 5, 1, 2, 0, 0, 8, 6, 9, 8, 9, 0, 6, 2, 1, 0, 9, 8, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 9, 8, 9, 0, 1, 2, 8, 0, 9, 8, 9, 8, 9, 0, 1, 2, 0, 9],
  demands := [(1, 2), (1, 4), (2, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (64, ((24 : ℚ) / (1 : ℚ))), (165, ((49 : ℚ) / (2 : ℚ))), (330, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2197_valid : lpqSparseCertificateCheck lpqOrder10Cert2197 = true := by
  decide +kernel

theorem lpqOrder10Cert2197_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2197 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2197_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2197.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2197 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2197 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2197 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2197 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2197 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2197 lpqOrder10Cert2197_semantic_valid) s

theorem lpqOrder10Cert2197_real_primal_bound (x : Fin lpqOrder10Cert2197.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2197 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2197 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2197 lpqOrder10Cert2197_valid x h

def lpqOrder10Cert2198 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5225,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 4, 2, 3, 3, 1, 3, 1, 4, 2, 4, 0, 4, 5, 3, 5, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 5, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 5, 3, 2, 4, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 9, 0, 1, 0, 1, 0, 9, 1, 9, 8, 9, 0, 1, 0, 1, 1, 7, 9, 2, 8, 9, 0, 1, 2, 1, 2, 9, 8, 9, 3, 9, 0, 1, 0, 3, 1, 9, 9, 9, 8, 4, 0, 1, 0, 1, 4, 5, 9, 7, 8, 9, 5, 1, 0, 1, 0, 9, 6, 9, 8, 9, 0, 6, 0, 1, 1, 7, 9, 7, 8, 9, 0, 1, 7, 1, 0, 9, 8, 9, 8, 9, 0, 1, 0, 8, 1, 9, 9, 9, 8, 9, 0, 1, 0, 1, 9],
  demands := [(0, 3), (2, 3), (3, 4), (5, 6), (5, 8), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(165, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2198_valid : lpqSparseCertificateCheck lpqOrder10Cert2198 = true := by
  decide +kernel

theorem lpqOrder10Cert2198_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2198 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2198_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2198.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2198 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2198 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2198 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2198 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2198 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2198 lpqOrder10Cert2198_semantic_valid) s

theorem lpqOrder10Cert2198_real_primal_bound (x : Fin lpqOrder10Cert2198.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2198 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2198 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2198 lpqOrder10Cert2198_valid x h

def lpqOrder10Cert2199 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5226,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 6, 2, 4, 4, 1, 7, 1, 5, 3, 6, 0, 4, 2, 4, 7, 1, 5, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 7, 3, 5, 5, 0, 8, 2, 6, 4, 7, 1, 5, 3, 5, 8, 0, 6, 2, 4, 1, 5, 1, 3, 3, 2, 6, 0, 4, 2, 5, 1, 3, 1, 3, 6, 2, 4, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 3, 2, 7, 1, 9, 8, 9, 0, 1, 2, 1, 3, 7, 8, 2, 9, 9, 0, 1, 2, 3, 2, 7, 8, 9, 3, 9, 0, 1, 2, 3, 3, 7, 8, 9, 9, 4, 0, 1, 2, 3, 4, 5, 8, 7, 9, 9, 5, 1, 0, 3, 2, 7, 6, 9, 8, 9, 0, 6, 2, 1, 3, 7, 8, 7, 9, 9, 0, 1, 7, 3, 2, 7, 8, 9, 8, 9, 0, 1, 2, 8, 3, 7, 8, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 1), (0, 3), (0, 4), (1, 2), (1, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9), (7, 8)],
  weights := [49, 25, 25, 25, 25, 81, 49, 25, 49, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ))), (429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((7 : ℚ) / (1 : ℚ)))],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2199_valid : lpqSparseCertificateCheck lpqOrder10Cert2199 = true := by
  decide +kernel

theorem lpqOrder10Cert2199_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2199 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2199_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2199.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2199 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2199 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2199 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2199 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2199 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2199 lpqOrder10Cert2199_semantic_valid) s

theorem lpqOrder10Cert2199_real_primal_bound (x : Fin lpqOrder10Cert2199.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2199 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2199 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2199 lpqOrder10Cert2199_valid x h

def lpqOrder10Cert2200 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5227,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 4, 2, 4, 5, 1, 5, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 5, 3, 5, 6, 0, 6, 2, 4, 1, 5, 1, 3, 3, 2, 6, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 3, 0, 9, 1, 9, 8, 9, 0, 1, 0, 1, 3, 7, 8, 2, 9, 9, 0, 1, 2, 3, 2, 9, 8, 9, 3, 9, 0, 1, 0, 3, 3, 9, 8, 9, 9, 4, 0, 1, 0, 3, 4, 5, 8, 7, 9, 9, 5, 1, 0, 3, 0, 9, 6, 9, 8, 9, 0, 6, 0, 1, 3, 7, 8, 7, 9, 9, 0, 1, 7, 3, 0, 9, 8, 9, 8, 9, 0, 1, 0, 8, 3, 9, 8, 9, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 1), (1, 2), (1, 4), (5, 6), (5, 8), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(161, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2200_valid : lpqSparseCertificateCheck lpqOrder10Cert2200 = true := by
  decide +kernel

theorem lpqOrder10Cert2200_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2200 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2200_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2200.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2200 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2200 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2200 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2200 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2200 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2200 lpqOrder10Cert2200_semantic_valid) s

theorem lpqOrder10Cert2200_real_primal_bound (x : Fin lpqOrder10Cert2200.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2200 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2200 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2200 lpqOrder10Cert2200_valid x h

def lpqOrder10Cert2201 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5228,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 0, 1, 0, 1, 0, 9, 1, 9, 8, 9, 0, 1, 0, 1, 1, 7, 9, 2, 9, 9, 0, 1, 2, 1, 2, 9, 8, 9, 3, 9, 0, 1, 0, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 1, 4, 5, 9, 7, 9, 9, 5, 1, 0, 1, 0, 9, 6, 9, 8, 9, 0, 6, 0, 1, 1, 7, 9, 7, 9, 9, 0, 1, 7, 1, 0, 9, 8, 9, 8, 9, 0, 1, 0, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(161, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2201_valid : lpqSparseCertificateCheck lpqOrder10Cert2201 = true := by
  decide +kernel

theorem lpqOrder10Cert2201_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2201 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2201_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2201.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2201 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2201 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2201 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2201 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2201 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2201 lpqOrder10Cert2201_semantic_valid) s

theorem lpqOrder10Cert2201_real_primal_bound (x : Fin lpqOrder10Cert2201.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2201 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2201 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2201 lpqOrder10Cert2201_valid x h

def lpqOrder10Cert2202 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5240,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 4, 2, 3, 3, 1, 3, 1, 2, 2, 4, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 9, 8, 9, 0, 1, 0, 1, 1, 7, 9, 2, 8, 9, 0, 1, 2, 0, 2, 8, 8, 7, 3, 9, 0, 1, 0, 3, 0, 9, 9, 9, 8, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 9, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 7, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 8, 9, 0, 1, 0, 0, 9],
  demands := [(2, 3), (3, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(36, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2202_valid : lpqSparseCertificateCheck lpqOrder10Cert2202 = true := by
  decide +kernel

theorem lpqOrder10Cert2202_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2202 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2202_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2202.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2202 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2202 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2202 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2202 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2202 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2202 lpqOrder10Cert2202_semantic_valid) s

theorem lpqOrder10Cert2202_real_primal_bound (x : Fin lpqOrder10Cert2202.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2202 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2202 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2202 lpqOrder10Cert2202_valid x h

def lpqOrder10Cert2203 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5241,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 5, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 5, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 7, 8, 9, 0, 1, 0, 1, 0, 7, 8, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 0, 3, 3, 9, 8, 9, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 7, 8, 9, 0, 6, 0, 1, 0, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 7, 8, 9, 0, 1, 0, 8, 0, 9, 8, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 2), (1, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2203_valid : lpqSparseCertificateCheck lpqOrder10Cert2203 = true := by
  decide +kernel

theorem lpqOrder10Cert2203_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2203 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2203_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2203.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2203 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2203 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2203 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2203 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2203 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2203 lpqOrder10Cert2203_semantic_valid) s

theorem lpqOrder10Cert2203_real_primal_bound (x : Fin lpqOrder10Cert2203.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2203 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2203 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2203 lpqOrder10Cert2203_valid x h

def lpqOrder10Cert2204 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5242,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 2, 8, 1, 9, 8, 9, 0, 1, 0, 1, 1, 7, 9, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 0, 3, 3, 8, 9, 9, 9, 4, 0, 1, 2, 1, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 2, 8, 6, 9, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 7, 8, 9, 0, 1, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2204_valid : lpqSparseCertificateCheck lpqOrder10Cert2204 = true := by
  decide +kernel

theorem lpqOrder10Cert2204_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2204 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2204_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2204.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2204 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2204 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2204 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2204 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2204 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2204 lpqOrder10Cert2204_semantic_valid) s

theorem lpqOrder10Cert2204_real_primal_bound (x : Fin lpqOrder10Cert2204.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2204 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2204 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2204 lpqOrder10Cert2204_valid x h

def lpqOrder10Cert2205 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5243,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 9, 8, 9, 0, 1, 0, 1, 1, 7, 9, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 0, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 9, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 7, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2205_valid : lpqSparseCertificateCheck lpqOrder10Cert2205 = true := by
  decide +kernel

theorem lpqOrder10Cert2205_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2205 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2205_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2205.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2205 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2205 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2205 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2205 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2205 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2205 lpqOrder10Cert2205_semantic_valid) s

theorem lpqOrder10Cert2205_real_primal_bound (x : Fin lpqOrder10Cert2205.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2205 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2205 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2205 lpqOrder10Cert2205_valid x h

def lpqOrder10Cert2206 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5266,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 6, 4, 1, 5, 1, 5, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 2, 2, 0, 4, 2, 3, 3, 1, 3, 1, 6, 2, 4, 0, 4, 7, 3, 5, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 5, 3, 7, 5, 0, 6, 2, 6, 4, 5, 1, 3, 3, 3, 6, 0, 4, 2, 2, 1, 3, 1, 5, 3, 2, 4, 0, 4, 2, 5, 1, 3, 1, 3, 6, 2, 4, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 9, 0, 1, 0, 1, 2, 7, 1, 9, 8, 9, 0, 1, 2, 1, 1, 7, 9, 2, 8, 9, 0, 1, 2, 1, 2, 7, 8, 9, 3, 9, 0, 1, 2, 3, 1, 7, 9, 9, 8, 4, 0, 1, 2, 1, 4, 5, 9, 7, 8, 9, 5, 1, 0, 1, 2, 7, 6, 9, 8, 9, 0, 6, 2, 1, 1, 7, 9, 7, 8, 9, 0, 1, 7, 1, 2, 7, 8, 9, 8, 9, 0, 1, 2, 8, 1, 7, 9, 9, 8, 9, 0, 1, 2, 1, 9],
  demands := [(0, 1), (0, 3), (0, 4), (2, 3), (3, 4), (5, 6), (5, 8), (5, 9), (6, 7), (7, 8)],
  weights := [25, 49, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(165, ((24 : ℚ) / (1 : ℚ))), (429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2206_valid : lpqSparseCertificateCheck lpqOrder10Cert2206 = true := by
  decide +kernel

theorem lpqOrder10Cert2206_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2206 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2206_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2206.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2206 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2206 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2206 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2206 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2206 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2206 lpqOrder10Cert2206_semantic_valid) s

theorem lpqOrder10Cert2206_real_primal_bound (x : Fin lpqOrder10Cert2206.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2206 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2206 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2206 lpqOrder10Cert2206_valid x h

def lpqOrder10Cert2207 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5268,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 4, 2, 4, 3, 1, 3, 1, 3, 2, 4, 0, 4, 4, 3, 5, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 5, 3, 5, 4, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 7, 8, 9, 0, 1, 0, 1, 0, 7, 8, 2, 8, 9, 0, 1, 2, 0, 0, 8, 8, 7, 3, 9, 0, 1, 0, 3, 3, 9, 8, 7, 9, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 7, 8, 9, 0, 6, 0, 1, 0, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 7, 8, 9, 0, 1, 0, 8, 0, 9, 8, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 2), (1, 4), (2, 3), (2, 4), (5, 6), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2207_valid : lpqSparseCertificateCheck lpqOrder10Cert2207 = true := by
  decide +kernel

theorem lpqOrder10Cert2207_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2207 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2207_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2207.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2207 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2207 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2207 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2207 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2207 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2207 lpqOrder10Cert2207_semantic_valid) s

theorem lpqOrder10Cert2207_real_primal_bound (x : Fin lpqOrder10Cert2207.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2207 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2207 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2207 lpqOrder10Cert2207_valid x h

end Erdos23
