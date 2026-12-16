module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3264 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9635,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 9, 5, 0, 0, 1, 0, 6, 5, 6, 7, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 7, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3264_valid : lpqSparseCertificateCheck lpqOrder10Cert3264 = true := by
  decide +kernel

theorem lpqOrder10Cert3264_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3264 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3264_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3264.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3264 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3264 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3264 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3264 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3264 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3264 lpqOrder10Cert3264_semantic_valid) s

theorem lpqOrder10Cert3264_real_primal_bound (x : Fin lpqOrder10Cert3264.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3264 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3264 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3264 lpqOrder10Cert3264_valid x h

def lpqOrder10Cert3265 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9636,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 0, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 9, 5, 0, 0, 1, 0, 6, 5, 6, 7, 9, 0, 6, 0, 2, 0, 7, 7, 7, 7, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3265_valid : lpqSparseCertificateCheck lpqOrder10Cert3265 = true := by
  decide +kernel

theorem lpqOrder10Cert3265_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3265 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3265_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3265.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3265 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3265 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3265 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3265 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3265 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3265 lpqOrder10Cert3265_semantic_valid) s

theorem lpqOrder10Cert3265_real_primal_bound (x : Fin lpqOrder10Cert3265.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3265 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3265 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3265 lpqOrder10Cert3265_valid x h

def lpqOrder10Cert3266 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9637,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 1, 1, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 6, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 8, 0, 1, 3, 3, 1, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 7, 8, 5, 0, 1, 1, 1, 6, 6, 7, 7, 8, 0, 6, 1, 1, 1, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3266_valid : lpqSparseCertificateCheck lpqOrder10Cert3266 = true := by
  decide +kernel

theorem lpqOrder10Cert3266_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3266 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3266_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3266.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3266 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3266 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3266 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3266 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3266 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3266 lpqOrder10Cert3266_semantic_valid) s

theorem lpqOrder10Cert3266_real_primal_bound (x : Fin lpqOrder10Cert3266.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3266 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3266 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3266 lpqOrder10Cert3266_valid x h

def lpqOrder10Cert3267 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9638,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 4, 4, 1, 1, 5, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 8, 8, 8, 1, 1, 2, 0, 0, 8, 5, 2, 7, 8, 0, 0, 2, 2, 2, 8, 5, 7, 3, 8, 0, 0, 3, 3, 2, 8, 5, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 5, 7, 7, 8, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 0, 9, 5, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3267_valid : lpqSparseCertificateCheck lpqOrder10Cert3267 = true := by
  decide +kernel

theorem lpqOrder10Cert3267_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3267 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3267_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3267.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3267 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3267 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3267 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3267 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3267 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3267 lpqOrder10Cert3267_semantic_valid) s

theorem lpqOrder10Cert3267_real_primal_bound (x : Fin lpqOrder10Cert3267.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3267 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3267 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3267 lpqOrder10Cert3267_valid x h

def lpqOrder10Cert3268 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9639,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 1, 3, 5, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 0, 1, 3, 5, 1, 7, 8, 8, 1, 0, 1, 1, 3, 6, 7, 2, 8, 8, 0, 2, 2, 2, 3, 5, 8, 8, 3, 8, 1, 2, 1, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 0, 1, 3, 6, 5, 6, 8, 8, 0, 6, 0, 2, 3, 7, 7, 7, 8, 8, 0, 0, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 5, 8, 8, 9, 9, 1, 2, 1, 3, 9],
  demands := [(0, 3), (0, 4), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3268_valid : lpqSparseCertificateCheck lpqOrder10Cert3268 = true := by
  decide +kernel

theorem lpqOrder10Cert3268_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3268 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3268_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3268.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3268 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3268 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3268 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3268 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3268 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3268 lpqOrder10Cert3268_semantic_valid) s

theorem lpqOrder10Cert3268_real_primal_bound (x : Fin lpqOrder10Cert3268.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3268 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3268 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3268 lpqOrder10Cert3268_valid x h

def lpqOrder10Cert3269 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9640,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 0, 0, 3, 5, 1, 7, 8, 8, 1, 0, 1, 1, 3, 6, 7, 2, 8, 8, 0, 2, 2, 2, 3, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 8, 8, 5, 0, 0, 0, 3, 6, 5, 6, 8, 8, 0, 6, 0, 0, 3, 7, 7, 7, 8, 8, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 3, 8, 8, 8, 9, 9, 0, 0, 0, 3, 9],
  demands := [(5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3269_valid : lpqSparseCertificateCheck lpqOrder10Cert3269 = true := by
  decide +kernel

theorem lpqOrder10Cert3269_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3269 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3269_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3269.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3269 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3269 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3269 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3269 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3269 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3269 lpqOrder10Cert3269_semantic_valid) s

theorem lpqOrder10Cert3269_real_primal_bound (x : Fin lpqOrder10Cert3269.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3269 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3269 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3269 lpqOrder10Cert3269_valid x h

def lpqOrder10Cert3270 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9643,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 0, 6, 6, 2, 8, 9, 9, 2, 0, 2, 0, 7, 7, 8, 3, 9, 9, 0, 3, 3, 0, 9, 6, 6, 7, 4, 9, 0, 0, 0, 4, 9, 6, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 6, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3270_valid : lpqSparseCertificateCheck lpqOrder10Cert3270 = true := by
  decide +kernel

theorem lpqOrder10Cert3270_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3270 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3270_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3270.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3270 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3270 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3270 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3270 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3270 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3270 lpqOrder10Cert3270_semantic_valid) s

theorem lpqOrder10Cert3270_real_primal_bound (x : Fin lpqOrder10Cert3270.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3270 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3270 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3270 lpqOrder10Cert3270_valid x h

def lpqOrder10Cert3271 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9645,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 5, 5, 5, 0, 2, 6, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 5, 3, 1, 1, 1, 6, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 1, 1, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 6, 8, 2, 7, 7, 0, 1, 2, 2, 2, 6, 8, 7, 3, 7, 0, 1, 3, 3, 2, 6, 9, 7, 7, 4, 0, 1, 4, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 1, 1, 6, 6, 8, 8, 9, 0, 6, 2, 1, 1, 6, 8, 7, 7, 7, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 1, 6, 9, 9, 8, 9, 0, 1, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3271_valid : lpqSparseCertificateCheck lpqOrder10Cert3271 = true := by
  decide +kernel

theorem lpqOrder10Cert3271_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3271 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3271_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3271.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3271 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3271 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3271 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3271 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3271 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3271 lpqOrder10Cert3271_semantic_valid) s

theorem lpqOrder10Cert3271_real_primal_bound (x : Fin lpqOrder10Cert3271.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3271 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3271 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3271 lpqOrder10Cert3271_valid x h

def lpqOrder10Cert3272 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9646,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 5, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 2, 8, 1, 6, 7, 7, 0, 1, 1, 2, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 9, 7, 4, 0, 1, 4, 3, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 2, 8, 6, 6, 7, 7, 0, 6, 1, 2, 2, 8, 7, 6, 7, 7, 0, 1, 7, 3, 3, 8, 6, 8, 8, 9, 0, 2, 3, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 1), (0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3272_valid : lpqSparseCertificateCheck lpqOrder10Cert3272 = true := by
  decide +kernel

theorem lpqOrder10Cert3272_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3272 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3272_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3272.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3272 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3272 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3272 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3272 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3272 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3272 lpqOrder10Cert3272_semantic_valid) s

theorem lpqOrder10Cert3272_real_primal_bound (x : Fin lpqOrder10Cert3272.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3272 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3272 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3272 lpqOrder10Cert3272_valid x h

def lpqOrder10Cert3273 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9647,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 5, 5, 3, 3, 0, 6, 4, 2, 4, 5, 1, 1, 3, 3, 6, 0, 2, 4, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 9, 8, 8, 0, 1, 3, 0, 3, 8, 1, 6, 7, 7, 0, 1, 1, 3, 2, 8, 6, 2, 9, 9, 0, 2, 1, 3, 2, 8, 7, 9, 3, 7, 0, 1, 3, 3, 3, 8, 7, 9, 7, 4, 0, 1, 4, 4, 4, 5, 7, 9, 8, 8, 5, 1, 3, 0, 3, 8, 6, 6, 7, 7, 0, 6, 1, 3, 2, 8, 7, 6, 7, 7, 0, 1, 7, 3, 3, 8, 7, 9, 8, 8, 0, 1, 3, 8, 3, 8, 6, 9, 9, 9, 0, 2, 3, 3, 9],
  demands := [(0, 1), (0, 2), (5, 6), (5, 7), (5, 9), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3273_valid : lpqSparseCertificateCheck lpqOrder10Cert3273 = true := by
  decide +kernel

theorem lpqOrder10Cert3273_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3273 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3273_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3273.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3273 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3273 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3273 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3273 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3273 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3273 lpqOrder10Cert3273_semantic_valid) s

theorem lpqOrder10Cert3273_real_primal_bound (x : Fin lpqOrder10Cert3273.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3273 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3273 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3273 lpqOrder10Cert3273_valid x h

def lpqOrder10Cert3274 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9648,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 1, 3, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 4, 2, 0, 5, 5, 3, 3, 1, 1, 1, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 1, 3, 5, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 3, 5, 1, 7, 7, 9, 1, 0, 1, 1, 3, 6, 7, 2, 7, 9, 0, 2, 2, 2, 3, 8, 7, 7, 3, 9, 1, 2, 3, 3, 3, 8, 7, 7, 9, 4, 1, 2, 3, 3, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 3, 6, 5, 6, 8, 9, 0, 6, 2, 0, 3, 5, 7, 7, 7, 9, 1, 2, 7, 1, 3, 8, 8, 8, 8, 9, 0, 0, 1, 8, 3, 8, 7, 7, 9, 9, 1, 2, 3, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3274_valid : lpqSparseCertificateCheck lpqOrder10Cert3274 = true := by
  decide +kernel

theorem lpqOrder10Cert3274_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3274 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3274_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3274.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3274 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3274 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3274 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3274 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3274 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3274 lpqOrder10Cert3274_semantic_valid) s

theorem lpqOrder10Cert3274_real_primal_bound (x : Fin lpqOrder10Cert3274.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3274 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3274 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3274 lpqOrder10Cert3274_valid x h

def lpqOrder10Cert3275 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9649,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 9, 0, 0, 1, 2, 1, 5, 1, 9, 7, 9, 1, 0, 1, 3, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 5, 7, 8, 3, 8, 1, 2, 3, 3, 1, 6, 9, 8, 8, 4, 1, 2, 3, 4, 4, 5, 5, 6, 7, 9, 5, 0, 1, 2, 1, 6, 5, 6, 8, 8, 0, 6, 1, 2, 2, 5, 7, 9, 7, 9, 1, 0, 7, 3, 1, 6, 9, 8, 8, 8, 0, 2, 3, 8, 2, 5, 9, 9, 7, 9, 1, 2, 1, 2, 9],
  demands := [(0, 3), (0, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3275_valid : lpqSparseCertificateCheck lpqOrder10Cert3275 = true := by
  decide +kernel

theorem lpqOrder10Cert3275_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3275 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3275_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3275.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3275 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3275 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3275 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3275 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3275 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3275 lpqOrder10Cert3275_semantic_valid) s

theorem lpqOrder10Cert3275_real_primal_bound (x : Fin lpqOrder10Cert3275.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3275 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3275 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3275 lpqOrder10Cert3275_valid x h

def lpqOrder10Cert3276 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9650,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 5, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 3, 1, 1, 5, 1, 8, 8, 9, 1, 0, 3, 1, 1, 6, 8, 2, 8, 9, 0, 2, 3, 2, 2, 5, 8, 8, 3, 7, 1, 2, 3, 3, 4, 5, 9, 9, 7, 4, 1, 2, 4, 3, 4, 5, 5, 6, 8, 9, 5, 0, 3, 1, 1, 6, 5, 6, 8, 9, 0, 6, 3, 2, 2, 5, 8, 8, 7, 7, 1, 2, 7, 3, 4, 5, 8, 8, 8, 9, 1, 2, 3, 8, 1, 5, 9, 9, 8, 9, 1, 2, 4, 1, 9],
  demands := [(0, 3), (0, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(76, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3276_valid : lpqSparseCertificateCheck lpqOrder10Cert3276 = true := by
  decide +kernel

theorem lpqOrder10Cert3276_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3276 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3276_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3276.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3276 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3276 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3276 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3276 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3276 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3276 lpqOrder10Cert3276_semantic_valid) s

theorem lpqOrder10Cert3276_real_primal_bound (x : Fin lpqOrder10Cert3276.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3276 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3276 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3276 lpqOrder10Cert3276_valid x h

def lpqOrder10Cert3277 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9651,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 0, 4, 5, 1, 7, 7, 8, 1, 0, 1, 1, 3, 6, 7, 2, 7, 8, 0, 2, 2, 2, 3, 5, 7, 7, 3, 9, 1, 2, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 0, 4, 6, 5, 6, 7, 8, 0, 6, 2, 0, 4, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 8, 8, 8, 7, 8, 0, 0, 1, 8, 4, 8, 7, 7, 9, 9, 1, 2, 3, 4, 9],
  demands := [(0, 3), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3277_valid : lpqSparseCertificateCheck lpqOrder10Cert3277 = true := by
  decide +kernel

theorem lpqOrder10Cert3277_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3277 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3277_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3277.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3277 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3277 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3277 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3277 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3277 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3277 lpqOrder10Cert3277_semantic_valid) s

theorem lpqOrder10Cert3277_real_primal_bound (x : Fin lpqOrder10Cert3277.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3277 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3277 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3277 lpqOrder10Cert3277_valid x h

def lpqOrder10Cert3278 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9652,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 4, 1, 3, 3, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 3, 1, 0, 5, 1, 8, 8, 9, 1, 0, 3, 1, 0, 6, 8, 2, 8, 9, 0, 2, 3, 2, 0, 9, 8, 8, 3, 7, 1, 2, 3, 3, 3, 9, 8, 8, 7, 4, 0, 0, 4, 3, 4, 5, 5, 6, 9, 9, 5, 0, 3, 1, 0, 6, 5, 6, 9, 9, 0, 6, 3, 2, 0, 9, 8, 8, 7, 7, 1, 2, 7, 3, 3, 5, 8, 8, 8, 7, 1, 2, 3, 8, 3, 9, 5, 6, 9, 9, 0, 0, 3, 3, 9],
  demands := [(1, 4), (2, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3278_valid : lpqSparseCertificateCheck lpqOrder10Cert3278 = true := by
  decide +kernel

theorem lpqOrder10Cert3278_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3278 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3278_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3278.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3278 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3278 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3278 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3278 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3278 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3278 lpqOrder10Cert3278_semantic_valid) s

theorem lpqOrder10Cert3278_real_primal_bound (x : Fin lpqOrder10Cert3278.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3278 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3278 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3278 lpqOrder10Cert3278_valid x h

def lpqOrder10Cert3279 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9653,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 3, 5, 1, 7, 7, 8, 1, 0, 1, 1, 3, 6, 7, 2, 7, 8, 0, 2, 2, 0, 3, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 6, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 3, 6, 5, 6, 8, 8, 0, 6, 2, 0, 3, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 8, 8, 6, 8, 8, 0, 0, 1, 8, 3, 8, 7, 7, 9, 9, 1, 2, 3, 3, 9],
  demands := [(2, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3279_valid : lpqSparseCertificateCheck lpqOrder10Cert3279 = true := by
  decide +kernel

theorem lpqOrder10Cert3279_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3279 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3279_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3279.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3279 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3279 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3279 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3279 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3279 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3279 lpqOrder10Cert3279_semantic_valid) s

theorem lpqOrder10Cert3279_real_primal_bound (x : Fin lpqOrder10Cert3279.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3279 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3279 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3279 lpqOrder10Cert3279_valid x h

def lpqOrder10Cert3280 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9654,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 1, 3, 5, 1, 7, 7, 8, 1, 0, 1, 1, 3, 6, 7, 2, 7, 8, 0, 2, 2, 2, 3, 5, 7, 7, 3, 8, 1, 2, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 1, 3, 6, 5, 6, 7, 8, 0, 6, 2, 2, 3, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 5, 7, 7, 9, 9, 1, 2, 3, 3, 9],
  demands := [(0, 3), (0, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3280_valid : lpqSparseCertificateCheck lpqOrder10Cert3280 = true := by
  decide +kernel

theorem lpqOrder10Cert3280_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3280 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3280_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3280.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3280 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3280 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3280 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3280 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3280 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3280 lpqOrder10Cert3280_semantic_valid) s

theorem lpqOrder10Cert3280_real_primal_bound (x : Fin lpqOrder10Cert3280.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3280 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3280 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3280 lpqOrder10Cert3280_valid x h

def lpqOrder10Cert3281 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9655,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 3, 5, 1, 7, 7, 8, 1, 0, 1, 1, 3, 6, 7, 2, 7, 8, 0, 2, 2, 2, 3, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 3, 6, 5, 6, 8, 8, 0, 6, 2, 0, 3, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 8, 8, 8, 8, 8, 0, 0, 1, 8, 3, 8, 7, 7, 9, 9, 1, 2, 3, 3, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3281_valid : lpqSparseCertificateCheck lpqOrder10Cert3281 = true := by
  decide +kernel

theorem lpqOrder10Cert3281_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3281 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3281_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3281.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3281 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3281 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3281 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3281 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3281 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3281 lpqOrder10Cert3281_semantic_valid) s

theorem lpqOrder10Cert3281_real_primal_bound (x : Fin lpqOrder10Cert3281.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3281 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3281 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3281 lpqOrder10Cert3281_valid x h

def lpqOrder10Cert3282 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9666,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 4, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 1, 6, 1, 6, 8, 9, 9, 1, 0, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 1, 7, 8, 8, 3, 7, 9, 0, 3, 3, 4, 7, 9, 6, 7, 4, 9, 0, 4, 3, 4, 6, 9, 6, 8, 9, 5, 1, 4, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 1, 7, 6, 6, 7, 7, 9, 0, 7, 3, 4, 6, 8, 8, 8, 9, 9, 1, 3, 8, 1, 6, 9, 6, 8, 9, 9, 1, 4, 1, 9],
  demands := [(0, 5), (2, 4), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3282_valid : lpqSparseCertificateCheck lpqOrder10Cert3282 = true := by
  decide +kernel

theorem lpqOrder10Cert3282_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3282 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3282_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3282.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3282 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3282 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3282 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3282 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3282 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3282 lpqOrder10Cert3282_semantic_valid) s

theorem lpqOrder10Cert3282_real_primal_bound (x : Fin lpqOrder10Cert3282.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3282 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3282 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3282 lpqOrder10Cert3282_valid x h

def lpqOrder10Cert3283 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9668,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 0, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3283_valid : lpqSparseCertificateCheck lpqOrder10Cert3283 = true := by
  decide +kernel

theorem lpqOrder10Cert3283_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3283 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3283_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3283.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3283 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3283 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3283 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3283 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3283 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3283 lpqOrder10Cert3283_semantic_valid) s

theorem lpqOrder10Cert3283_real_primal_bound (x : Fin lpqOrder10Cert3283.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3283 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3283 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3283 lpqOrder10Cert3283_valid x h

def lpqOrder10Cert3284 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9669,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 3, 5, 1, 7, 7, 8, 1, 0, 1, 1, 3, 6, 7, 2, 7, 8, 0, 2, 2, 2, 3, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 3, 6, 5, 6, 7, 8, 0, 6, 0, 0, 3, 7, 7, 7, 7, 8, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 3, 7, 7, 7, 9, 9, 0, 0, 3, 3, 9],
  demands := [(5, 9), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3284_valid : lpqSparseCertificateCheck lpqOrder10Cert3284 = true := by
  decide +kernel

theorem lpqOrder10Cert3284_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3284 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3284_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3284.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3284 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3284 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3284 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3284 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3284 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3284 lpqOrder10Cert3284_semantic_valid) s

theorem lpqOrder10Cert3284_real_primal_bound (x : Fin lpqOrder10Cert3284.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3284 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3284 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3284 lpqOrder10Cert3284_valid x h

def lpqOrder10Cert3285 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9672,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 4, 6, 4, 1, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 6, 2, 0, 2, 5, 5, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 5, 3, 2, 0, 4, 4, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 3, 5, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 9, 7, 9, 0, 0, 2, 2, 0, 5, 1, 9, 7, 9, 1, 1, 2, 2, 0, 9, 5, 2, 7, 8, 0, 0, 2, 2, 2, 9, 5, 7, 3, 8, 0, 0, 3, 3, 2, 9, 5, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 9, 7, 9, 5, 0, 2, 2, 0, 6, 6, 9, 7, 9, 0, 6, 2, 2, 0, 9, 5, 7, 7, 8, 0, 0, 7, 2, 2, 9, 5, 8, 8, 8, 0, 0, 2, 8, 2, 9, 5, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3285_valid : lpqSparseCertificateCheck lpqOrder10Cert3285 = true := by
  decide +kernel

theorem lpqOrder10Cert3285_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3285 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3285_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3285.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3285 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3285 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3285 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3285 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3285 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3285 lpqOrder10Cert3285_semantic_valid) s

theorem lpqOrder10Cert3285_real_primal_bound (x : Fin lpqOrder10Cert3285.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3285 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3285 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3285 lpqOrder10Cert3285_valid x h

def lpqOrder10Cert3286 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9673,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 2, 2, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 4, 2, 0, 2, 4, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 5, 5, 3, 3, 0, 6, 2, 4, 4, 5, 1, 1, 3, 3, 6, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 7, 0, 1, 0, 3, 3, 7, 1, 6, 8, 9, 0, 1, 3, 1, 1, 7, 6, 2, 8, 9, 0, 2, 3, 2, 1, 7, 8, 8, 3, 7, 0, 1, 3, 3, 3, 7, 9, 8, 7, 4, 0, 1, 4, 3, 4, 5, 8, 8, 7, 7, 5, 1, 0, 3, 3, 7, 6, 6, 8, 9, 0, 6, 3, 1, 1, 7, 8, 8, 7, 7, 0, 1, 7, 3, 3, 7, 8, 8, 8, 9, 0, 1, 3, 8, 1, 7, 9, 6, 9, 9, 0, 1, 3, 1, 9],
  demands := [(0, 1), (0, 2), (2, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(423, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3286_valid : lpqSparseCertificateCheck lpqOrder10Cert3286 = true := by
  decide +kernel

theorem lpqOrder10Cert3286_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3286 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3286_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3286.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3286 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3286 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3286 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3286 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3286 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3286 lpqOrder10Cert3286_semantic_valid) s

theorem lpqOrder10Cert3286_real_primal_bound (x : Fin lpqOrder10Cert3286.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3286 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3286 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3286 lpqOrder10Cert3286_valid x h

def lpqOrder10Cert3287 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9674,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 4, 2, 2, 1, 3, 3, 1, 3, 2, 4, 0, 2, 4, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 3, 5, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 5, 2, 0, 4, 4, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 4, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 3, 1, 0, 5, 1, 6, 8, 8, 1, 0, 3, 1, 0, 6, 5, 2, 9, 7, 0, 2, 3, 3, 2, 9, 8, 9, 3, 7, 1, 0, 3, 3, 3, 9, 8, 9, 7, 4, 1, 0, 4, 4, 3, 5, 5, 6, 9, 8, 5, 0, 3, 1, 0, 6, 5, 6, 9, 8, 0, 6, 3, 1, 0, 9, 8, 9, 7, 7, 1, 0, 7, 3, 3, 5, 8, 9, 8, 8, 1, 0, 3, 8, 3, 9, 5, 9, 9, 7, 0, 0, 3, 3, 9],
  demands := [(0, 4), (1, 2), (2, 4), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(205, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3287_valid : lpqSparseCertificateCheck lpqOrder10Cert3287 = true := by
  decide +kernel

theorem lpqOrder10Cert3287_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3287 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3287_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3287.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3287 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3287 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3287 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3287 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3287 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3287 lpqOrder10Cert3287_semantic_valid) s

theorem lpqOrder10Cert3287_real_primal_bound (x : Fin lpqOrder10Cert3287.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3287 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3287 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3287 lpqOrder10Cert3287_valid x h

def lpqOrder10Cert3288 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9675,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 3, 5, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 5, 2, 0, 4, 2, 4, 5, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 3, 1, 1, 5, 1, 8, 8, 9, 1, 0, 3, 1, 1, 6, 8, 2, 8, 9, 0, 2, 3, 2, 1, 5, 8, 8, 3, 7, 1, 2, 3, 3, 3, 5, 9, 8, 7, 4, 1, 2, 4, 3, 4, 5, 5, 6, 8, 9, 5, 0, 3, 1, 1, 6, 5, 6, 8, 9, 0, 6, 3, 2, 1, 5, 8, 8, 7, 7, 1, 2, 7, 3, 3, 5, 8, 8, 8, 9, 1, 2, 3, 8, 1, 5, 9, 8, 9, 9, 1, 0, 3, 1, 9],
  demands := [(0, 3), (0, 4), (2, 4), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3288_valid : lpqSparseCertificateCheck lpqOrder10Cert3288 = true := by
  decide +kernel

theorem lpqOrder10Cert3288_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3288 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3288_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3288.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3288 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3288 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3288 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3288 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3288 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3288 lpqOrder10Cert3288_semantic_valid) s

theorem lpqOrder10Cert3288_real_primal_bound (x : Fin lpqOrder10Cert3288.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3288 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3288 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3288 lpqOrder10Cert3288_valid x h

def lpqOrder10Cert3289 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9676,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 3, 5, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 5, 2, 0, 4, 2, 4, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 3, 0, 1, 5, 1, 8, 8, 9, 1, 0, 3, 1, 1, 6, 8, 2, 8, 9, 0, 2, 3, 2, 1, 8, 8, 8, 3, 7, 0, 0, 3, 3, 3, 8, 9, 8, 7, 4, 1, 0, 4, 3, 4, 5, 5, 6, 8, 9, 5, 0, 3, 0, 1, 6, 5, 6, 8, 9, 0, 6, 3, 0, 1, 8, 8, 8, 7, 7, 0, 0, 7, 3, 3, 8, 8, 8, 8, 9, 0, 0, 3, 8, 1, 5, 9, 8, 9, 9, 1, 0, 3, 1, 9],
  demands := [(0, 4), (2, 4), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3289_valid : lpqSparseCertificateCheck lpqOrder10Cert3289 = true := by
  decide +kernel

theorem lpqOrder10Cert3289_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3289 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3289_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3289.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3289 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3289 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3289 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3289 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3289 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3289 lpqOrder10Cert3289_semantic_valid) s

theorem lpqOrder10Cert3289_real_primal_bound (x : Fin lpqOrder10Cert3289.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3289 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3289 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3289 lpqOrder10Cert3289_valid x h

def lpqOrder10Cert3290 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9677,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 4, 2, 0, 5, 3, 1, 3, 1, 1, 5, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 2, 3, 0, 3, 8, 1, 6, 7, 7, 0, 1, 1, 2, 1, 8, 6, 2, 8, 7, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 0, 1, 3, 3, 3, 8, 7, 6, 7, 4, 0, 1, 4, 3, 4, 5, 6, 8, 8, 7, 5, 2, 3, 0, 3, 8, 6, 6, 7, 7, 0, 6, 1, 2, 1, 8, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 6, 8, 8, 7, 0, 2, 3, 8, 3, 8, 9, 6, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 1), (0, 4), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(365, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3290_valid : lpqSparseCertificateCheck lpqOrder10Cert3290 = true := by
  decide +kernel

theorem lpqOrder10Cert3290_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3290 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3290_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3290.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3290 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3290 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3290 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3290 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3290 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3290 lpqOrder10Cert3290_semantic_valid) s

theorem lpqOrder10Cert3290_real_primal_bound (x : Fin lpqOrder10Cert3290.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3290 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3290 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3290 lpqOrder10Cert3290_valid x h

def lpqOrder10Cert3291 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9678,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 1, 1, 5, 3, 5, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 6, 4, 2, 2, 0, 7, 5, 1, 3, 1, 1, 3, 5, 5, 7, 0, 2, 6, 4, 6, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 5, 3, 1, 1, 1, 6, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 6, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 0, 2, 1, 2, 6, 1, 8, 8, 7, 0, 1, 2, 1, 2, 6, 8, 2, 7, 7, 0, 1, 2, 2, 2, 6, 8, 7, 3, 7, 0, 1, 3, 3, 3, 6, 8, 7, 7, 4, 0, 1, 4, 2, 4, 5, 6, 8, 8, 7, 5, 0, 2, 1, 2, 6, 6, 8, 8, 7, 0, 6, 2, 1, 2, 6, 8, 7, 7, 7, 0, 1, 7, 2, 2, 6, 8, 8, 8, 7, 0, 1, 2, 8, 2, 6, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3291_valid : lpqSparseCertificateCheck lpqOrder10Cert3291 = true := by
  decide +kernel

theorem lpqOrder10Cert3291_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3291 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3291_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3291.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3291 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3291 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3291 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3291 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3291 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3291 lpqOrder10Cert3291_semantic_valid) s

theorem lpqOrder10Cert3291_real_primal_bound (x : Fin lpqOrder10Cert3291.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3291 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3291 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3291 lpqOrder10Cert3291_valid x h

def lpqOrder10Cert3292 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9679,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 2, 2, 1, 3, 3, 1, 1, 2, 4, 0, 4, 4, 3, 1, 5, 5, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 4, 2, 3, 3, 5, 1, 1, 4, 4, 0, 2, 2, 3, 1, 5, 1, 1, 2, 4, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 3, 1, 0, 5, 1, 6, 8, 8, 1, 0, 3, 1, 1, 6, 5, 2, 9, 9, 0, 2, 3, 1, 0, 9, 8, 6, 3, 7, 1, 0, 3, 3, 3, 9, 8, 6, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 3, 1, 0, 6, 5, 6, 9, 9, 0, 6, 3, 1, 0, 9, 8, 6, 7, 7, 1, 0, 7, 3, 3, 5, 8, 6, 8, 8, 1, 0, 3, 8, 1, 9, 9, 6, 9, 9, 0, 0, 3, 1, 9],
  demands := [(1, 2), (2, 3), (2, 4), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3292_valid : lpqSparseCertificateCheck lpqOrder10Cert3292 = true := by
  decide +kernel

theorem lpqOrder10Cert3292_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3292 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3292_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3292.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3292 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3292 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3292 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3292 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3292 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3292 lpqOrder10Cert3292_semantic_valid) s

theorem lpqOrder10Cert3292_real_primal_bound (x : Fin lpqOrder10Cert3292.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3292 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3292 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3292 lpqOrder10Cert3292_valid x h

def lpqOrder10Cert3293 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9680,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 2, 2, 5, 1, 6, 7, 8, 1, 0, 1, 3, 3, 6, 5, 2, 8, 8, 0, 2, 3, 2, 2, 5, 7, 8, 3, 8, 1, 2, 3, 3, 3, 6, 7, 8, 8, 4, 0, 2, 3, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 2, 2, 6, 5, 6, 8, 8, 0, 6, 1, 2, 2, 5, 7, 8, 7, 8, 1, 0, 7, 3, 3, 6, 7, 8, 8, 8, 0, 2, 3, 8, 2, 6, 7, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 4), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(430, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3293_valid : lpqSparseCertificateCheck lpqOrder10Cert3293 = true := by
  decide +kernel

theorem lpqOrder10Cert3293_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3293 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3293_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3293.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3293 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3293 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3293 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3293 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3293 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3293 lpqOrder10Cert3293_semantic_valid) s

theorem lpqOrder10Cert3293_real_primal_bound (x : Fin lpqOrder10Cert3293.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3293 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3293 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3293 lpqOrder10Cert3293_valid x h

def lpqOrder10Cert3294 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9681,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 2, 2, 1, 3, 3, 1, 3, 2, 4, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 4, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 3, 1, 0, 5, 1, 6, 8, 8, 1, 0, 3, 1, 0, 6, 5, 2, 9, 9, 0, 2, 3, 3, 2, 9, 8, 9, 3, 7, 1, 0, 3, 3, 3, 9, 8, 9, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 3, 1, 0, 6, 5, 6, 9, 9, 0, 6, 3, 1, 0, 9, 8, 9, 7, 7, 1, 0, 7, 3, 3, 5, 8, 9, 8, 8, 1, 0, 3, 8, 3, 9, 5, 9, 9, 9, 0, 0, 3, 3, 9],
  demands := [(1, 2), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3294_valid : lpqSparseCertificateCheck lpqOrder10Cert3294 = true := by
  decide +kernel

theorem lpqOrder10Cert3294_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3294 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3294_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3294.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3294 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3294 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3294 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3294 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3294 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3294 lpqOrder10Cert3294_semantic_valid) s

theorem lpqOrder10Cert3294_real_primal_bound (x : Fin lpqOrder10Cert3294.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3294 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3294 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3294 lpqOrder10Cert3294_valid x h

def lpqOrder10Cert3295 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9682,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 4, 2, 5, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 1, 1, 5, 1, 9, 8, 8, 1, 0, 3, 1, 1, 6, 9, 2, 9, 9, 0, 2, 3, 1, 2, 5, 8, 9, 3, 7, 1, 2, 3, 3, 3, 5, 8, 9, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 3, 1, 1, 6, 5, 6, 9, 9, 0, 6, 3, 1, 2, 5, 8, 9, 7, 7, 1, 2, 7, 3, 3, 5, 8, 9, 8, 8, 1, 0, 3, 8, 1, 5, 9, 9, 9, 9, 1, 2, 3, 1, 9],
  demands := [(0, 3), (0, 4), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(461, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3295_valid : lpqSparseCertificateCheck lpqOrder10Cert3295 = true := by
  decide +kernel

theorem lpqOrder10Cert3295_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3295 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3295_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3295.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3295 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3295 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3295 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3295 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3295 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3295 lpqOrder10Cert3295_semantic_valid) s

theorem lpqOrder10Cert3295_real_primal_bound (x : Fin lpqOrder10Cert3295.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3295 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3295 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3295 lpqOrder10Cert3295_valid x h

def lpqOrder10Cert3296 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9683,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 4, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 3, 1, 0, 5, 1, 9, 8, 8, 1, 0, 3, 1, 1, 6, 9, 2, 9, 9, 0, 2, 3, 1, 2, 9, 8, 9, 3, 7, 1, 0, 3, 3, 3, 9, 8, 9, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 3, 1, 0, 6, 5, 6, 9, 9, 0, 6, 3, 1, 0, 9, 8, 9, 7, 7, 1, 0, 7, 3, 3, 5, 8, 9, 8, 8, 1, 0, 3, 8, 1, 9, 9, 9, 9, 9, 0, 0, 3, 1, 9],
  demands := [(5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3296_valid : lpqSparseCertificateCheck lpqOrder10Cert3296 = true := by
  decide +kernel

theorem lpqOrder10Cert3296_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3296 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3296_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3296.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3296 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3296 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3296 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3296 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3296 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3296 lpqOrder10Cert3296_semantic_valid) s

theorem lpqOrder10Cert3296_real_primal_bound (x : Fin lpqOrder10Cert3296.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3296 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3296 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3296 lpqOrder10Cert3296_valid x h

def lpqOrder10Cert3297 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9697,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 4, 2, 0, 2, 3, 1, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 5, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 5, 2, 2, 0, 4, 1, 3, 3, 3, 1, 1, 2, 2, 4, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 1, 0, 6, 1, 6, 8, 7, 9, 1, 0, 1, 0, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 8, 8, 3, 7, 9, 0, 3, 3, 0, 7, 6, 6, 7, 4, 9, 0, 4, 3, 4, 9, 6, 6, 7, 9, 5, 0, 0, 1, 5, 6, 6, 6, 7, 7, 9, 6, 0, 1, 0, 7, 6, 6, 7, 7, 9, 0, 7, 3, 0, 6, 8, 8, 8, 7, 9, 1, 3, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 1, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(167, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3297_valid : lpqSparseCertificateCheck lpqOrder10Cert3297 = true := by
  decide +kernel

theorem lpqOrder10Cert3297_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3297 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3297_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3297.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3297 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3297 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3297 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3297 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3297 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3297 lpqOrder10Cert3297_semantic_valid) s

theorem lpqOrder10Cert3297_real_primal_bound (x : Fin lpqOrder10Cert3297.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3297 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3297 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3297 lpqOrder10Cert3297_valid x h

def lpqOrder10Cert3298 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9700,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 0, 0, 6, 6, 2, 7, 8, 8, 2, 0, 2, 0, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 6, 8, 7, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3298_valid : lpqSparseCertificateCheck lpqOrder10Cert3298 = true := by
  decide +kernel

theorem lpqOrder10Cert3298_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3298 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3298_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3298.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3298 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3298 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3298 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3298 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3298 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3298 lpqOrder10Cert3298_semantic_valid) s

theorem lpqOrder10Cert3298_real_primal_bound (x : Fin lpqOrder10Cert3298.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3298 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3298 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3298 lpqOrder10Cert3298_valid x h

def lpqOrder10Cert3299 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9701,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 0, 0, 5, 1, 9, 8, 8, 1, 0, 3, 1, 1, 6, 9, 2, 9, 9, 0, 2, 3, 0, 2, 8, 8, 9, 3, 7, 0, 0, 3, 3, 3, 8, 8, 9, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 3, 0, 0, 6, 5, 6, 8, 8, 0, 6, 3, 0, 0, 8, 8, 9, 7, 7, 0, 0, 7, 3, 3, 8, 8, 6, 8, 8, 0, 0, 3, 8, 0, 9, 9, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3299_valid : lpqSparseCertificateCheck lpqOrder10Cert3299 = true := by
  decide +kernel

theorem lpqOrder10Cert3299_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3299 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3299_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3299.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3299 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3299 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3299 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3299 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3299 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3299 lpqOrder10Cert3299_semantic_valid) s

theorem lpqOrder10Cert3299_real_primal_bound (x : Fin lpqOrder10Cert3299.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3299 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3299 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3299 lpqOrder10Cert3299_valid x h

def lpqOrder10Cert3300 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9705,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 1, 3, 5, 1, 7, 7, 8, 1, 0, 1, 1, 3, 6, 7, 2, 7, 8, 0, 2, 2, 2, 3, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 1, 3, 6, 5, 6, 7, 8, 0, 6, 0, 2, 3, 7, 7, 7, 7, 8, 0, 0, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 7, 7, 7, 9, 9, 0, 0, 3, 3, 9],
  demands := [(0, 4), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3300_valid : lpqSparseCertificateCheck lpqOrder10Cert3300 = true := by
  decide +kernel

theorem lpqOrder10Cert3300_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3300 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3300_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3300.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3300 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3300 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3300 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3300 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3300 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3300 lpqOrder10Cert3300_semantic_valid) s

theorem lpqOrder10Cert3300_real_primal_bound (x : Fin lpqOrder10Cert3300.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3300 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3300 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3300 lpqOrder10Cert3300_valid x h

def lpqOrder10Cert3301 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9706,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 0, 1, 5, 1, 9, 8, 8, 1, 0, 3, 1, 1, 6, 9, 2, 9, 9, 0, 2, 3, 0, 2, 8, 8, 9, 3, 7, 0, 0, 3, 3, 3, 8, 8, 9, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 3, 0, 1, 6, 5, 6, 8, 8, 0, 6, 3, 0, 2, 8, 8, 9, 7, 7, 0, 0, 7, 3, 3, 8, 8, 6, 8, 8, 0, 0, 3, 8, 1, 5, 9, 9, 9, 9, 1, 2, 3, 1, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3301_valid : lpqSparseCertificateCheck lpqOrder10Cert3301 = true := by
  decide +kernel

theorem lpqOrder10Cert3301_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3301 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3301_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3301.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3301 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3301 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3301 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3301 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3301 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3301 lpqOrder10Cert3301_semantic_valid) s

theorem lpqOrder10Cert3301_real_primal_bound (x : Fin lpqOrder10Cert3301.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3301 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3301 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3301 lpqOrder10Cert3301_valid x h

def lpqOrder10Cert3302 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9707,
  edges := [(0, 5), (0, 6), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 5, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 1, 1, 5, 1, 8, 8, 8, 1, 0, 3, 1, 1, 6, 8, 2, 8, 8, 0, 2, 3, 2, 2, 5, 8, 8, 3, 7, 1, 2, 3, 3, 3, 5, 8, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 3, 1, 1, 6, 5, 6, 8, 8, 0, 6, 3, 2, 2, 5, 8, 8, 7, 7, 1, 2, 7, 3, 3, 5, 8, 8, 8, 8, 1, 2, 3, 8, 1, 5, 9, 9, 9, 9, 1, 2, 3, 1, 9],
  demands := [(0, 3), (0, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3302_valid : lpqSparseCertificateCheck lpqOrder10Cert3302 = true := by
  decide +kernel

theorem lpqOrder10Cert3302_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3302 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3302_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3302.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3302 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3302 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3302 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3302 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3302 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3302 lpqOrder10Cert3302_semantic_valid) s

theorem lpqOrder10Cert3302_real_primal_bound (x : Fin lpqOrder10Cert3302.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3302 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3302 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3302 lpqOrder10Cert3302_valid x h

def lpqOrder10Cert3303 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9708,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 3, 1, 0, 5, 1, 8, 8, 8, 1, 0, 3, 1, 1, 6, 8, 2, 8, 8, 0, 2, 3, 2, 2, 9, 8, 8, 3, 7, 1, 2, 3, 3, 3, 9, 8, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 3, 1, 0, 6, 5, 6, 9, 9, 0, 6, 3, 2, 0, 9, 8, 8, 7, 7, 1, 2, 7, 3, 3, 5, 8, 8, 8, 8, 1, 2, 3, 8, 1, 9, 9, 9, 9, 9, 0, 0, 3, 1, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3303_valid : lpqSparseCertificateCheck lpqOrder10Cert3303 = true := by
  decide +kernel

theorem lpqOrder10Cert3303_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3303 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3303_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3303.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3303 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3303 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3303 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3303 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3303 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3303 lpqOrder10Cert3303_semantic_valid) s

theorem lpqOrder10Cert3303_real_primal_bound (x : Fin lpqOrder10Cert3303.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3303 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3303 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3303 lpqOrder10Cert3303_valid x h

def lpqOrder10Cert3304 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9712,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 3, 0, 0, 5, 1, 8, 8, 8, 1, 0, 3, 1, 1, 6, 8, 2, 8, 8, 0, 2, 3, 2, 2, 8, 8, 8, 3, 7, 0, 0, 3, 3, 3, 8, 8, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 3, 0, 0, 6, 5, 6, 8, 8, 0, 6, 3, 0, 0, 8, 8, 8, 7, 7, 0, 0, 7, 3, 3, 8, 8, 8, 8, 8, 0, 0, 3, 8, 0, 9, 9, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3304_valid : lpqSparseCertificateCheck lpqOrder10Cert3304 = true := by
  decide +kernel

theorem lpqOrder10Cert3304_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3304 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3304_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3304.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3304 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3304 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3304 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3304 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3304 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3304 lpqOrder10Cert3304_semantic_valid) s

theorem lpqOrder10Cert3304_real_primal_bound (x : Fin lpqOrder10Cert3304.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3304 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3304 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3304 lpqOrder10Cert3304_valid x h

def lpqOrder10Cert3305 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9738,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 4, 4, 2, 0, 4, 3, 1, 3, 3, 4, 2, 4, 2, 4, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 3, 3, 1, 1, 3, 2, 0, 2, 2, 3, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 1, 0, 6, 1, 6, 8, 7, 8, 1, 0, 1, 1, 6, 6, 2, 7, 7, 8, 2, 0, 1, 2, 7, 8, 6, 3, 7, 8, 0, 3, 3, 0, 7, 6, 6, 7, 4, 8, 0, 4, 3, 0, 6, 8, 6, 8, 7, 5, 1, 3, 5, 1, 6, 6, 6, 7, 7, 8, 6, 0, 1, 0, 7, 6, 6, 7, 7, 8, 0, 7, 3, 0, 6, 8, 6, 8, 7, 8, 1, 3, 8, 1, 9, 9, 9, 7, 7, 8, 0, 0, 1, 9],
  demands := [(0, 5), (1, 4), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (220, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3305_valid : lpqSparseCertificateCheck lpqOrder10Cert3305 = true := by
  decide +kernel

theorem lpqOrder10Cert3305_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3305 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3305_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3305.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3305 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3305 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3305 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3305 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3305 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3305 lpqOrder10Cert3305_semantic_valid) s

theorem lpqOrder10Cert3305_real_primal_bound (x : Fin lpqOrder10Cert3305.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3305 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3305 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3305 lpqOrder10Cert3305_valid x h

def lpqOrder10Cert3306 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9740,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 4, 3, 1, 3, 3, 1, 2, 2, 4, 0, 2, 3, 3, 1, 1, 3, 2, 2, 4, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 4, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 4, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 8, 0, 1, 3, 0, 0, 9, 1, 6, 7, 7, 0, 1, 1, 3, 1, 9, 6, 2, 7, 7, 0, 2, 1, 0, 2, 8, 7, 6, 3, 7, 0, 1, 3, 3, 1, 8, 7, 6, 7, 4, 0, 1, 4, 4, 1, 5, 9, 9, 8, 8, 5, 1, 3, 0, 0, 9, 6, 6, 7, 7, 0, 6, 1, 3, 1, 9, 7, 6, 7, 7, 0, 1, 7, 3, 1, 8, 9, 9, 8, 8, 0, 1, 3, 8, 0, 9, 9, 9, 8, 8, 0, 1, 1, 0, 9],
  demands := [(2, 3), (2, 4), (5, 6), (5, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (34, ((25 : ℚ) / (2 : ℚ))), (204, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3306_valid : lpqSparseCertificateCheck lpqOrder10Cert3306 = true := by
  decide +kernel

theorem lpqOrder10Cert3306_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3306 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3306_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3306.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3306 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3306 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3306 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3306 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3306 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3306 lpqOrder10Cert3306_semantic_valid) s

theorem lpqOrder10Cert3306_real_primal_bound (x : Fin lpqOrder10Cert3306.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3306 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3306 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3306 lpqOrder10Cert3306_valid x h

def lpqOrder10Cert3307 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9741,
  edges := [(0, 5), (0, 6), (1, 5), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 1, 4, 2, 3, 2, 0, 2, 3, 3, 1, 3, 2, 2, 1, 2, 2, 0, 3, 3, 3, 1, 2, 4, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 2, 3, 3, 3, 2, 0, 2, 4, 1, 1, 2, 1, 1, 3, 2, 2, 0, 2, 3, 1, 2, 1, 3, 1, 4, 4, 2, 0, 3, 3, 2, 4, 2, 2, 1, 1, 3, 3, 0, 2, 1, 2, 2, 4, 1, 1, 1, 3, 2, 0, 3, 3, 1, 1, 2, 2, 2, 2, 1, 3, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 9, 5, 1, 5, 1, 9, 8, 8, 1, 0, 9, 5, 1, 6, 9, 2, 7, 7, 0, 2, 9, 5, 2, 5, 9, 9, 3, 7, 8, 2, 3, 3, 7, 5, 9, 9, 7, 4, 8, 2, 4, 4, 7, 5, 5, 6, 8, 8, 5, 0, 9, 5, 1, 6, 5, 6, 8, 8, 0, 6, 9, 5, 2, 5, 9, 9, 7, 7, 8, 2, 7, 3, 7, 5, 5, 9, 8, 8, 8, 0, 3, 8, 7, 5, 9, 9, 7, 7, 1, 2, 9, 5, 9],
  demands := [(0, 7), (2, 8), (3, 6), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(204, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3307_valid : lpqSparseCertificateCheck lpqOrder10Cert3307 = true := by
  decide +kernel

theorem lpqOrder10Cert3307_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3307 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3307_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3307.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3307 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3307 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3307 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3307 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3307 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3307 lpqOrder10Cert3307_semantic_valid) s

theorem lpqOrder10Cert3307_real_primal_bound (x : Fin lpqOrder10Cert3307.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3307 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3307 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3307 lpqOrder10Cert3307_valid x h

def lpqOrder10Cert3308 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9742,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 4, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 1, 5, 1, 9, 8, 9, 1, 1, 2, 0, 1, 8, 9, 2, 7, 8, 0, 0, 2, 2, 2, 8, 9, 7, 3, 8, 0, 0, 3, 3, 2, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 1, 6, 6, 8, 8, 8, 0, 6, 2, 0, 1, 8, 9, 7, 7, 8, 0, 0, 7, 2, 2, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 5, 9, 9, 7, 9, 1, 1, 2, 2, 9],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3308_valid : lpqSparseCertificateCheck lpqOrder10Cert3308 = true := by
  decide +kernel

theorem lpqOrder10Cert3308_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3308 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3308_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3308.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3308 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3308 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3308 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3308 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3308 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3308 lpqOrder10Cert3308_semantic_valid) s

theorem lpqOrder10Cert3308_real_primal_bound (x : Fin lpqOrder10Cert3308.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3308 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3308 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3308 lpqOrder10Cert3308_valid x h

def lpqOrder10Cert3309 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9744,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 1, 1, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 2, 1, 7, 8, 8, 3, 8, 0, 1, 1, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 1, 1, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 1, 1, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3309_valid : lpqSparseCertificateCheck lpqOrder10Cert3309 = true := by
  decide +kernel

theorem lpqOrder10Cert3309_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3309 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3309_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3309.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3309 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3309 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3309 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3309 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3309 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3309 lpqOrder10Cert3309_semantic_valid) s

theorem lpqOrder10Cert3309_real_primal_bound (x : Fin lpqOrder10Cert3309.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3309 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3309 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3309 lpqOrder10Cert3309_valid x h

def lpqOrder10Cert3310 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9745,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 4, 3, 1, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 1, 1, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 7, 8, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(2, 3), (2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3310_valid : lpqSparseCertificateCheck lpqOrder10Cert3310 = true := by
  decide +kernel

theorem lpqOrder10Cert3310_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3310 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3310_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3310.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3310 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3310 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3310 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3310 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3310 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3310 lpqOrder10Cert3310_semantic_valid) s

theorem lpqOrder10Cert3310_real_primal_bound (x : Fin lpqOrder10Cert3310.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3310 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3310 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3310 lpqOrder10Cert3310_valid x h

def lpqOrder10Cert3311 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9746,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 8, 8, 0, 0, 2, 0, 0, 5, 1, 8, 8, 8, 1, 1, 2, 1, 0, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 8, 0, 0, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 2, 4, 4, 5, 5, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 0, 9, 5, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3311_valid : lpqSparseCertificateCheck lpqOrder10Cert3311 = true := by
  decide +kernel

theorem lpqOrder10Cert3311_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3311 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3311_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3311.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3311 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3311 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3311 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3311 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3311 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3311 lpqOrder10Cert3311_semantic_valid) s

theorem lpqOrder10Cert3311_real_primal_bound (x : Fin lpqOrder10Cert3311.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3311 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3311 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3311 lpqOrder10Cert3311_valid x h

end Erdos23
