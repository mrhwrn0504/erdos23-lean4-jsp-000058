module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2304 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5765,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 9), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 4, 1, 3, 1, 2, 3, 2, 0, 2, 3, 4, 3, 1, 1, 2, 3, 2, 2, 0, 5, 2, 3, 3, 1, 4, 1, 3, 3, 5, 0, 7, 2, 2, 4, 1, 6, 4, 4, 2, 7, 0, 5, 5, 3, 6, 1, 1, 3, 3, 2, 5, 0, 2, 2, 1, 4, 3, 1, 3, 2, 5, 2, 0, 2, 1, 4, 1, 1, 1, 4, 3, 2, 2, 0, 3, 2, 2, 2, 4, 1, 6, 1, 1, 3, 0, 5, 3, 3, 1, 6, 1, 4, 4, 2, 5, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 2, 7, 1, 7, 8, 9, 8, 1, 1, 6, 2, 7, 7, 2, 8, 9, 0, 1, 2, 5, 2, 5, 6, 7, 3, 9, 8, 8, 0, 3, 2, 7, 7, 9, 8, 4, 0, 1, 2, 5, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 2, 7, 6, 7, 8, 9, 8, 6, 1, 6, 2, 7, 7, 7, 8, 9, 0, 1, 7, 5, 2, 5, 6, 7, 8, 9, 8, 8, 0, 8, 2, 7, 7, 9, 8, 9, 0, 1, 2, 5, 9],
  demands := [(0, 4), (1, 4), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(266, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2304_valid : lpqSparseCertificateCheck lpqOrder10Cert2304 = true := by
  decide +kernel

theorem lpqOrder10Cert2304_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2304 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2304_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2304.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2304 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2304 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2304 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2304 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2304 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2304 lpqOrder10Cert2304_semantic_valid) s

theorem lpqOrder10Cert2304_real_primal_bound (x : Fin lpqOrder10Cert2304.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2304 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2304 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2304 lpqOrder10Cert2304_valid x h

def lpqOrder10Cert2305 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5766,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 5, 5, 3, 3, 1, 4, 6, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 5, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 4, 4, 6, 1, 1, 3, 3, 5, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 3, 7, 1, 7, 8, 8, 8, 1, 1, 6, 3, 7, 7, 2, 8, 8, 0, 1, 2, 5, 3, 5, 6, 7, 3, 8, 8, 8, 0, 3, 3, 5, 6, 7, 8, 4, 8, 8, 0, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 3, 7, 6, 7, 8, 8, 8, 6, 1, 6, 3, 7, 7, 7, 8, 8, 0, 1, 7, 5, 3, 5, 6, 7, 8, 8, 8, 8, 0, 8, 3, 5, 6, 7, 9, 9, 8, 8, 0, 3, 9],
  demands := [(0, 9), (1, 9), (2, 8), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(396, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2305_valid : lpqSparseCertificateCheck lpqOrder10Cert2305 = true := by
  decide +kernel

theorem lpqOrder10Cert2305_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2305 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2305_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2305.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2305 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2305 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2305 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2305 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2305 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2305 lpqOrder10Cert2305_semantic_valid) s

theorem lpqOrder10Cert2305_real_primal_bound (x : Fin lpqOrder10Cert2305.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2305 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2305 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2305 lpqOrder10Cert2305_valid x h

def lpqOrder10Cert2306 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5770,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 4, 5, 1, 3, 3, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 4, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 3, 5, 5, 3, 3, 0, 4, 2, 2, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 9, 0, 1, 0, 0, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 1, 1, 8, 7, 7, 3, 8, 9, 0, 3, 1, 1, 8, 8, 7, 7, 4, 9, 0, 1, 4, 0, 9, 9, 7, 7, 8, 5, 0, 1, 0, 5, 6, 8, 7, 7, 8, 9, 6, 1, 0, 0, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 7, 7, 8, 9, 0, 1, 8, 0, 9, 9, 7, 7, 8, 9, 0, 1, 0, 9],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2306_valid : lpqSparseCertificateCheck lpqOrder10Cert2306 = true := by
  decide +kernel

theorem lpqOrder10Cert2306_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2306 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2306_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2306.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2306 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2306 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2306 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2306 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2306 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2306 lpqOrder10Cert2306_semantic_valid) s

theorem lpqOrder10Cert2306_real_primal_bound (x : Fin lpqOrder10Cert2306.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2306 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2306 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2306 lpqOrder10Cert2306_valid x h

def lpqOrder10Cert2307 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5771,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 0, 7, 7, 2, 8, 9, 9, 0, 2, 0, 0, 8, 8, 7, 3, 9, 9, 0, 0, 3, 0, 9, 6, 7, 8, 4, 9, 0, 0, 0, 4, 9, 6, 7, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 7, 8, 9, 9, 0, 0, 8, 0, 9, 6, 7, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2307_valid : lpqSparseCertificateCheck lpqOrder10Cert2307 = true := by
  decide +kernel

theorem lpqOrder10Cert2307_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2307 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2307_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2307.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2307 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2307 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2307 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2307 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2307 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2307 lpqOrder10Cert2307_semantic_valid) s

theorem lpqOrder10Cert2307_real_primal_bound (x : Fin lpqOrder10Cert2307.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2307 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2307 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2307 lpqOrder10Cert2307_valid x h

def lpqOrder10Cert2308 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5775,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 2, 2, 0, 6, 6, 3, 3, 1, 5, 2, 4, 4, 6, 0, 2, 3, 3, 5, 1, 2, 4, 4, 6, 2, 0, 3, 3, 5, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 5, 5, 2, 2, 0, 4, 1, 3, 3, 5, 1, 1, 2, 2, 4, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 8, 9, 9, 0, 2, 2, 0, 6, 8, 8, 3, 9, 9, 1, 2, 3, 0, 9, 6, 7, 8, 4, 9, 0, 0, 1, 4, 9, 6, 7, 8, 9, 5, 0, 0, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 0, 7, 6, 7, 8, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 0, 9, 6, 7, 8, 9, 9, 0, 0, 1, 9],
  demands := [(0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(4, ((24 : ℚ) / (1 : ℚ))), (135, ((1 : ℚ) / (1 : ℚ))), (280, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2308_valid : lpqSparseCertificateCheck lpqOrder10Cert2308 = true := by
  decide +kernel

theorem lpqOrder10Cert2308_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2308 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2308_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2308.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2308 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2308 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2308 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2308 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2308 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2308 lpqOrder10Cert2308_semantic_valid) s

theorem lpqOrder10Cert2308_real_primal_bound (x : Fin lpqOrder10Cert2308.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2308 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2308 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2308 lpqOrder10Cert2308_valid x h

def lpqOrder10Cert2309 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5777,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 1, 4, 3, 1, 2, 3, 0, 3, 3, 2, 2, 1, 4, 2, 1, 2, 3, 0, 2, 3, 3, 4, 1, 1, 2, 2, 3, 2, 0, 3, 3, 4, 1, 1, 2, 3, 2, 3, 3, 0, 2, 3, 4, 2, 1, 1, 2, 3, 3, 2, 0, 3, 4, 2, 1, 4, 1, 4, 4, 3, 3, 0, 5, 3, 2, 3, 4, 1, 1, 4, 4, 5, 0, 2, 3, 1, 2, 1, 1, 2, 2, 3, 2, 0, 1, 2, 1, 2, 2, 1, 1, 2, 3, 1, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 2, 0, 5, 5, 1, 8, 8, 9, 9, 1, 2, 9, 1, 8, 9, 2, 7, 9, 0, 1, 2, 2, 8, 8, 9, 7, 3, 9, 0, 1, 3, 3, 8, 5, 9, 8, 8, 4, 9, 1, 2, 9, 4, 5, 9, 8, 8, 9, 5, 1, 2, 0, 5, 5, 6, 8, 8, 9, 9, 6, 2, 9, 1, 8, 9, 7, 7, 9, 0, 1, 7, 2, 8, 8, 9, 8, 8, 9, 0, 1, 2, 8, 8, 5, 9, 8, 8, 9, 9, 1, 2, 9, 9],
  demands := [(0, 6), (1, 7), (2, 6), (3, 6), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(313, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2309_valid : lpqSparseCertificateCheck lpqOrder10Cert2309 = true := by
  decide +kernel

theorem lpqOrder10Cert2309_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2309 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2309_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2309.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2309 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2309 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2309 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2309 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2309 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2309 lpqOrder10Cert2309_semantic_valid) s

theorem lpqOrder10Cert2309_real_primal_bound (x : Fin lpqOrder10Cert2309.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2309 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2309 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2309 lpqOrder10Cert2309_valid x h

def lpqOrder10Cert2310 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5778,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (2, 9), (3, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 4, 1, 3, 1, 2, 3, 2, 0, 2, 3, 4, 3, 1, 1, 2, 3, 2, 2, 0, 3, 2, 3, 3, 1, 2, 1, 3, 3, 3, 0, 5, 2, 2, 2, 1, 4, 4, 4, 2, 5, 0, 5, 5, 3, 4, 1, 1, 3, 3, 2, 5, 0, 2, 2, 1, 4, 3, 1, 3, 2, 5, 2, 0, 2, 1, 4, 1, 1, 1, 2, 3, 2, 2, 0, 1, 2, 2, 2, 2, 1, 4, 1, 1, 1, 0, 3, 3, 3, 1, 4, 1, 4, 4, 2, 3, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 2, 7, 1, 7, 8, 9, 8, 1, 1, 6, 2, 7, 7, 2, 8, 9, 0, 1, 2, 7, 2, 5, 6, 7, 3, 9, 8, 8, 8, 3, 2, 7, 7, 9, 8, 4, 0, 1, 2, 7, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 2, 7, 6, 7, 8, 9, 8, 6, 1, 6, 2, 7, 7, 7, 8, 9, 0, 1, 7, 7, 2, 5, 6, 7, 8, 9, 8, 8, 8, 8, 2, 7, 7, 9, 8, 9, 0, 1, 2, 7, 9],
  demands := [(0, 4), (1, 4), (3, 9), (4, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2310_valid : lpqSparseCertificateCheck lpqOrder10Cert2310 = true := by
  decide +kernel

theorem lpqOrder10Cert2310_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2310 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2310_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2310.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2310 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2310 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2310 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2310 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2310 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2310 lpqOrder10Cert2310_semantic_valid) s

theorem lpqOrder10Cert2310_real_primal_bound (x : Fin lpqOrder10Cert2310.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2310 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2310 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2310 lpqOrder10Cert2310_valid x h

def lpqOrder10Cert2311 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5779,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 3, 7, 1, 7, 8, 8, 8, 1, 1, 6, 3, 7, 7, 2, 8, 8, 0, 1, 2, 7, 3, 5, 6, 7, 3, 8, 8, 8, 8, 3, 3, 5, 6, 7, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 3, 7, 6, 7, 8, 8, 8, 6, 1, 6, 3, 7, 7, 7, 8, 8, 0, 1, 7, 7, 3, 5, 6, 7, 8, 8, 8, 8, 8, 8, 3, 5, 6, 7, 9, 9, 8, 8, 8, 3, 9],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2311_valid : lpqSparseCertificateCheck lpqOrder10Cert2311 = true := by
  decide +kernel

theorem lpqOrder10Cert2311_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2311 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2311_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2311.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2311 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2311 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2311 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2311 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2311 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2311 lpqOrder10Cert2311_semantic_valid) s

theorem lpqOrder10Cert2311_real_primal_bound (x : Fin lpqOrder10Cert2311.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2311 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2311 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2311 lpqOrder10Cert2311_valid x h

def lpqOrder10Cert2312 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5781,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 3, 1, 3, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 4, 4, 2, 4, 0, 5, 5, 3, 3, 1, 1, 3, 3, 5, 5, 0, 4, 4, 2, 4, 3, 1, 3, 5, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 9, 0, 1, 2, 0, 2, 8, 1, 8, 7, 9, 0, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 2, 2, 8, 8, 9, 7, 4, 0, 1, 2, 2, 4, 5, 8, 8, 7, 9, 5, 1, 2, 0, 2, 8, 6, 8, 7, 9, 0, 6, 2, 1, 2, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 7, 9, 0, 1, 2, 8, 2, 8, 8, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (3, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2312_valid : lpqSparseCertificateCheck lpqOrder10Cert2312 = true := by
  decide +kernel

theorem lpqOrder10Cert2312_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2312 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2312_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2312.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2312 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2312 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2312 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2312 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2312 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2312 lpqOrder10Cert2312_semantic_valid) s

theorem lpqOrder10Cert2312_real_primal_bound (x : Fin lpqOrder10Cert2312.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2312 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2312 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2312 lpqOrder10Cert2312_valid x h

def lpqOrder10Cert2313 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5783,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 6, 1, 3, 3, 1, 5, 2, 0, 2, 4, 6, 3, 1, 3, 1, 5, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 6, 6, 4, 2, 0, 7, 7, 3, 5, 1, 1, 3, 3, 5, 7, 0, 4, 4, 2, 6, 3, 1, 3, 5, 7, 4, 0, 4, 2, 6, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 5, 2, 2, 2, 0, 4, 5, 5, 3, 1, 1, 6, 6, 2, 4, 0],
  parents := [0, 8, 8, 7, 9, 0, 1, 2, 0, 3, 8, 1, 8, 7, 9, 0, 1, 2, 1, 3, 8, 8, 2, 7, 9, 0, 1, 2, 2, 3, 8, 8, 7, 3, 9, 0, 1, 3, 2, 3, 8, 8, 7, 9, 4, 0, 1, 3, 2, 4, 5, 8, 8, 7, 9, 5, 1, 2, 0, 3, 8, 6, 8, 7, 9, 0, 6, 2, 1, 3, 8, 8, 7, 7, 9, 0, 1, 7, 2, 3, 8, 8, 8, 7, 9, 0, 1, 2, 8, 3, 8, 8, 7, 9, 9, 0, 1, 3, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9), (8, 9)],
  weights := [25, 49, 25, 49, 25, 25, 25, 49, 25, 49, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (332, ((73 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2313_valid : lpqSparseCertificateCheck lpqOrder10Cert2313 = true := by
  decide +kernel

theorem lpqOrder10Cert2313_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2313 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2313_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2313.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2313 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2313 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2313 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2313 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2313 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2313 lpqOrder10Cert2313_semantic_valid) s

theorem lpqOrder10Cert2313_real_primal_bound (x : Fin lpqOrder10Cert2313.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2313 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2313 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2313 lpqOrder10Cert2313_valid x h

def lpqOrder10Cert2314 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5785,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 4, 2, 4, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 2, 8, 1, 8, 8, 9, 0, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 3, 2, 8, 8, 9, 7, 4, 0, 1, 2, 2, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 2, 8, 6, 8, 8, 9, 0, 6, 2, 1, 2, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 2, 8, 8, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (3, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (4 : ℚ))), (231, ((25 : ℚ) / (4 : ℚ))), (296, ((25 : ℚ) / (4 : ℚ))), (330, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2314_valid : lpqSparseCertificateCheck lpqOrder10Cert2314 = true := by
  decide +kernel

theorem lpqOrder10Cert2314_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2314 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2314_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2314.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2314 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2314 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2314 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2314 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2314 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2314 lpqOrder10Cert2314_semantic_valid) s

theorem lpqOrder10Cert2314_real_primal_bound (x : Fin lpqOrder10Cert2314.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2314 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2314 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2314 lpqOrder10Cert2314_valid x h

def lpqOrder10Cert2315 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5788,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 3, 5, 3, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 2, 0, 4, 8, 1, 8, 7, 8, 0, 1, 2, 1, 4, 8, 8, 2, 7, 8, 0, 1, 2, 2, 3, 8, 8, 7, 3, 9, 0, 1, 3, 2, 3, 8, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 8, 8, 7, 8, 5, 1, 2, 0, 4, 8, 6, 8, 7, 8, 0, 6, 2, 1, 4, 8, 8, 7, 7, 8, 0, 1, 7, 2, 3, 8, 8, 8, 7, 8, 0, 1, 2, 8, 4, 8, 8, 7, 9, 9, 0, 1, 3, 4, 9],
  demands := [(0, 3), (1, 3), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (324, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2315_valid : lpqSparseCertificateCheck lpqOrder10Cert2315 = true := by
  decide +kernel

theorem lpqOrder10Cert2315_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2315 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2315_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2315.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2315 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2315 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2315 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2315 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2315 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2315 lpqOrder10Cert2315_semantic_valid) s

theorem lpqOrder10Cert2315_real_primal_bound (x : Fin lpqOrder10Cert2315.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2315 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2315 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2315 lpqOrder10Cert2315_valid x h

def lpqOrder10Cert2316 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5791,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 2, 0, 2, 8, 1, 8, 8, 8, 0, 1, 2, 1, 2, 8, 8, 2, 7, 8, 0, 1, 2, 2, 2, 8, 8, 7, 3, 8, 0, 1, 3, 3, 2, 8, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 8, 8, 8, 5, 1, 2, 0, 2, 8, 6, 8, 8, 8, 0, 6, 2, 1, 2, 8, 8, 7, 7, 8, 0, 1, 7, 2, 2, 8, 8, 8, 8, 8, 0, 1, 2, 8, 2, 8, 8, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2316_valid : lpqSparseCertificateCheck lpqOrder10Cert2316 = true := by
  decide +kernel

theorem lpqOrder10Cert2316_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2316 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2316_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2316.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2316 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2316 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2316 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2316 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2316 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2316 lpqOrder10Cert2316_semantic_valid) s

theorem lpqOrder10Cert2316_real_primal_bound (x : Fin lpqOrder10Cert2316.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2316 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2316 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2316 lpqOrder10Cert2316_valid x h

def lpqOrder10Cert2317 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5792,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 4, 6, 2, 0, 4, 6, 5, 1, 3, 5, 2, 4, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 4, 6, 4, 0, 3, 5, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 5, 4, 0, 2, 4, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 5, 3, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 0, 0, 8, 6, 2, 7, 8, 9, 0, 2, 2, 0, 8, 6, 7, 3, 8, 9, 0, 3, 2, 0, 8, 6, 8, 7, 4, 9, 0, 2, 4, 0, 9, 6, 8, 7, 8, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 6, 7, 7, 8, 9, 0, 7, 2, 0, 8, 6, 8, 7, 8, 9, 0, 2, 8, 0, 9, 6, 8, 7, 8, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (4, 5), (6, 7), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (8, ((1 : ℚ) / (2 : ℚ))), (68, ((24 : ℚ) / (1 : ℚ))), (70, ((1 : ℚ) / (2 : ℚ))), (206, ((12 : ℚ) / (1 : ℚ))), (272, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((62 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2317_valid : lpqSparseCertificateCheck lpqOrder10Cert2317 = true := by
  decide +kernel

theorem lpqOrder10Cert2317_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2317 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2317_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2317.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2317 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2317 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2317 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2317 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2317 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2317 lpqOrder10Cert2317_semantic_valid) s

theorem lpqOrder10Cert2317_real_primal_bound (x : Fin lpqOrder10Cert2317.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2317 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2317 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2317 lpqOrder10Cert2317_valid x h

def lpqOrder10Cert2318 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5796,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 9), (7, 8), (8, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 1, 3, 2, 1, 2, 2, 0, 3, 3, 3, 3, 1, 2, 1, 2, 3, 3, 0, 2, 2, 4, 4, 1, 2, 1, 3, 3, 2, 0, 4, 4, 4, 1, 2, 3, 3, 3, 2, 4, 0, 4, 4, 3, 2, 1, 1, 3, 4, 4, 4, 0, 4, 3, 2, 3, 3, 1, 4, 4, 4, 4, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 3, 1, 3, 3, 2, 1, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 8, 0, 8, 8, 1, 7, 7, 9, 0, 1, 8, 1, 8, 8, 8, 2, 7, 9, 0, 1, 2, 7, 2, 8, 8, 7, 3, 9, 0, 1, 3, 7, 2, 8, 8, 9, 7, 4, 0, 1, 2, 9, 4, 5, 8, 7, 7, 9, 5, 1, 8, 0, 8, 8, 6, 7, 7, 9, 0, 6, 8, 1, 8, 8, 8, 7, 7, 9, 0, 1, 7, 7, 2, 8, 8, 7, 7, 9, 0, 1, 8, 8, 8, 8, 8, 9, 7, 9, 0, 1, 2, 9, 9],
  demands := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2318_valid : lpqSparseCertificateCheck lpqOrder10Cert2318 = true := by
  decide +kernel

theorem lpqOrder10Cert2318_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2318 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2318_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2318.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2318 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2318 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2318 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2318 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2318 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2318 lpqOrder10Cert2318_semantic_valid) s

theorem lpqOrder10Cert2318_real_primal_bound (x : Fin lpqOrder10Cert2318.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2318 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2318 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2318 lpqOrder10Cert2318_valid x h

def lpqOrder10Cert2319 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5797,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 2, 4, 2, 4, 0, 3, 5, 3, 3, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 3, 5, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 9, 0, 1, 2, 0, 0, 8, 1, 8, 7, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 2, 2, 9, 8, 9, 7, 4, 0, 1, 2, 0, 4, 5, 8, 8, 7, 9, 5, 1, 2, 0, 0, 8, 6, 8, 7, 9, 0, 6, 2, 1, 0, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 7, 9, 0, 1, 2, 8, 0, 9, 8, 9, 7, 9, 0, 1, 2, 0, 9],
  demands := [(0, 3), (1, 3), (1, 4), (3, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2319_valid : lpqSparseCertificateCheck lpqOrder10Cert2319 = true := by
  decide +kernel

theorem lpqOrder10Cert2319_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2319 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2319_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2319.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2319 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2319 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2319 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2319 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2319 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2319 lpqOrder10Cert2319_semantic_valid) s

theorem lpqOrder10Cert2319_real_primal_bound (x : Fin lpqOrder10Cert2319.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2319 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2319 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2319 lpqOrder10Cert2319_valid x h

def lpqOrder10Cert2320 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5799,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 3, 2, 9, 8, 9, 8, 4, 0, 1, 2, 0, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 0, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 8, 9, 8, 9, 0, 1, 2, 0, 9],
  demands := [(1, 4), (3, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ))), (231, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2320_valid : lpqSparseCertificateCheck lpqOrder10Cert2320 = true := by
  decide +kernel

theorem lpqOrder10Cert2320_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2320 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2320_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2320.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2320 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2320 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2320 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2320 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2320 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2320 lpqOrder10Cert2320_semantic_valid) s

theorem lpqOrder10Cert2320_real_primal_bound (x : Fin lpqOrder10Cert2320.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2320 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2320 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2320 lpqOrder10Cert2320_valid x h

def lpqOrder10Cert2321 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5800,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 3, 1, 2, 4, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 7, 8, 0, 1, 2, 0, 0, 9, 1, 9, 7, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 8, 0, 1, 2, 2, 2, 8, 9, 7, 3, 8, 0, 1, 3, 2, 2, 8, 9, 8, 7, 4, 0, 1, 2, 4, 4, 5, 9, 8, 7, 8, 5, 1, 2, 0, 0, 9, 6, 9, 7, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 8, 0, 1, 7, 2, 2, 8, 9, 8, 7, 8, 0, 1, 2, 8, 0, 9, 9, 9, 7, 9, 0, 1, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ))), (68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2321_valid : lpqSparseCertificateCheck lpqOrder10Cert2321 = true := by
  decide +kernel

theorem lpqOrder10Cert2321_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2321 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2321_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2321.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2321 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2321 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2321 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2321 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2321 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2321 lpqOrder10Cert2321_semantic_valid) s

theorem lpqOrder10Cert2321_real_primal_bound (x : Fin lpqOrder10Cert2321.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2321 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2321 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2321 lpqOrder10Cert2321_valid x h

def lpqOrder10Cert2322 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5801,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 1, 5, 3, 1, 3, 4, 0, 4, 2, 2, 5, 1, 3, 3, 1, 2, 4, 0, 2, 2, 3, 5, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 5, 3, 0, 6, 4, 2, 4, 5, 1, 5, 3, 3, 6, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 8, 7, 8, 0, 1, 2, 0, 4, 8, 1, 7, 9, 9, 0, 1, 3, 4, 1, 8, 9, 2, 7, 8, 0, 1, 2, 2, 3, 8, 9, 7, 3, 9, 0, 1, 3, 2, 3, 8, 9, 8, 9, 4, 0, 1, 2, 4, 4, 5, 9, 8, 7, 8, 5, 1, 2, 0, 4, 8, 6, 7, 9, 9, 0, 6, 3, 4, 1, 8, 9, 7, 7, 8, 0, 1, 7, 2, 3, 8, 9, 8, 7, 8, 0, 1, 2, 8, 4, 8, 9, 7, 9, 9, 0, 1, 3, 4, 9],
  demands := [(0, 1), (0, 3), (1, 2), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (462, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2322_valid : lpqSparseCertificateCheck lpqOrder10Cert2322 = true := by
  decide +kernel

theorem lpqOrder10Cert2322_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2322 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2322_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2322.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2322 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2322 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2322 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2322 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2322 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2322 lpqOrder10Cert2322_semantic_valid) s

theorem lpqOrder10Cert2322_real_primal_bound (x : Fin lpqOrder10Cert2322.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2322 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2322 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2322 lpqOrder10Cert2322_valid x h

def lpqOrder10Cert2323 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5802,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 4, 2, 2, 3, 1, 3, 3, 1, 2, 4, 0, 2, 2, 3, 5, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 5, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 3, 1, 2, 4, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 9, 8, 0, 1, 2, 0, 0, 9, 1, 8, 9, 9, 0, 1, 3, 0, 1, 8, 9, 2, 7, 8, 0, 1, 2, 2, 3, 9, 9, 7, 3, 9, 0, 1, 3, 2, 3, 8, 9, 8, 9, 4, 0, 1, 2, 4, 4, 5, 9, 8, 9, 8, 5, 1, 2, 0, 0, 9, 6, 8, 9, 9, 0, 6, 3, 0, 1, 8, 9, 7, 7, 8, 0, 1, 7, 2, 3, 8, 9, 8, 9, 8, 0, 1, 2, 8, 0, 9, 9, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(1, 2), (5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2323_valid : lpqSparseCertificateCheck lpqOrder10Cert2323 = true := by
  decide +kernel

theorem lpqOrder10Cert2323_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2323 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2323_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2323.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2323 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2323 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2323 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2323 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2323 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2323 lpqOrder10Cert2323_semantic_valid) s

theorem lpqOrder10Cert2323_real_primal_bound (x : Fin lpqOrder10Cert2323.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2323 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2323 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2323 lpqOrder10Cert2323_valid x h

def lpqOrder10Cert2324 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5804,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 1, 5, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 5, 3, 0, 6, 4, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 8, 7, 8, 0, 1, 2, 0, 2, 8, 1, 9, 9, 9, 0, 1, 2, 2, 1, 8, 9, 2, 7, 8, 0, 1, 2, 2, 2, 8, 9, 7, 3, 9, 0, 1, 3, 2, 3, 8, 9, 8, 9, 4, 0, 1, 2, 4, 4, 5, 9, 8, 7, 8, 5, 1, 2, 0, 2, 8, 6, 9, 9, 9, 0, 6, 2, 2, 1, 8, 9, 7, 7, 8, 0, 1, 7, 2, 2, 8, 9, 8, 7, 8, 0, 1, 2, 8, 2, 8, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 3), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((24 : ℚ) / (1 : ℚ))), (33, ((1 : ℚ) / (2 : ℚ))), (462, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2324_valid : lpqSparseCertificateCheck lpqOrder10Cert2324 = true := by
  decide +kernel

theorem lpqOrder10Cert2324_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2324 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2324_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2324.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2324 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2324 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2324 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2324 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2324 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2324 lpqOrder10Cert2324_semantic_valid) s

theorem lpqOrder10Cert2324_real_primal_bound (x : Fin lpqOrder10Cert2324.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2324 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2324 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2324 lpqOrder10Cert2324_valid x h

def lpqOrder10Cert2325 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5805,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 3, 1, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 9, 8, 0, 1, 2, 0, 0, 9, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 8, 0, 1, 2, 2, 2, 9, 9, 7, 3, 9, 0, 1, 3, 2, 3, 8, 9, 8, 9, 4, 0, 1, 2, 4, 4, 5, 9, 8, 9, 8, 5, 1, 2, 0, 0, 9, 6, 9, 9, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 8, 0, 1, 7, 2, 2, 8, 9, 8, 9, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2325_valid : lpqSparseCertificateCheck lpqOrder10Cert2325 = true := by
  decide +kernel

theorem lpqOrder10Cert2325_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2325 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2325_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2325.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2325 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2325 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2325 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2325 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2325 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2325 lpqOrder10Cert2325_semantic_valid) s

theorem lpqOrder10Cert2325_real_primal_bound (x : Fin lpqOrder10Cert2325.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2325 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2325 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2325 lpqOrder10Cert2325_valid x h

def lpqOrder10Cert2326 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5818,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 4, 6, 4, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 4, 2, 6, 2, 0, 4, 3, 5, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 9, 8, 9, 0, 2, 1, 0, 9, 8, 7, 3, 8, 9, 1, 0, 3, 3, 6, 8, 7, 8, 4, 9, 1, 0, 4, 3, 9, 6, 7, 9, 8, 5, 0, 0, 3, 5, 6, 6, 7, 9, 8, 9, 6, 0, 1, 0, 7, 6, 7, 9, 8, 9, 0, 7, 1, 0, 6, 8, 7, 8, 8, 9, 1, 0, 8, 3, 9, 6, 7, 9, 8, 9, 0, 0, 3, 9],
  demands := [(0, 4), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(8, ((1 : ℚ) / (1 : ℚ))), (16, ((1 : ℚ) / (1 : ℚ))), (66, ((24 : ℚ) / (1 : ℚ))), (141, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2326_valid : lpqSparseCertificateCheck lpqOrder10Cert2326 = true := by
  decide +kernel

theorem lpqOrder10Cert2326_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2326 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2326_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2326.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2326 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2326 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2326 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2326 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2326 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2326 lpqOrder10Cert2326_semantic_valid) s

theorem lpqOrder10Cert2326_real_primal_bound (x : Fin lpqOrder10Cert2326.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2326 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2326 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2326 lpqOrder10Cert2326_valid x h

def lpqOrder10Cert2327 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5822,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 0, 1, 0, 7, 6, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 6, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2327_valid : lpqSparseCertificateCheck lpqOrder10Cert2327 = true := by
  decide +kernel

theorem lpqOrder10Cert2327_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2327 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2327_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2327.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2327 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2327 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2327 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2327 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2327 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2327 lpqOrder10Cert2327_semantic_valid) s

theorem lpqOrder10Cert2327_real_primal_bound (x : Fin lpqOrder10Cert2327.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2327 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2327 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2327 lpqOrder10Cert2327_valid x h

def lpqOrder10Cert2328 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5823,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 3, 2, 9, 9, 9, 8, 4, 0, 1, 2, 0, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 1, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 8, 9, 0, 1, 2, 0, 9],
  demands := [(3, 4), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (68, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2328_valid : lpqSparseCertificateCheck lpqOrder10Cert2328 = true := by
  decide +kernel

theorem lpqOrder10Cert2328_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2328 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2328_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2328.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2328 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2328 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2328 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2328 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2328 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2328 lpqOrder10Cert2328_semantic_valid) s

theorem lpqOrder10Cert2328_real_primal_bound (x : Fin lpqOrder10Cert2328.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2328 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2328 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2328 lpqOrder10Cert2328_valid x h

def lpqOrder10Cert2329 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5824,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 2, 0, 0, 8, 1, 8, 7, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 1, 2, 2, 2, 8, 8, 7, 3, 8, 0, 1, 3, 2, 2, 8, 8, 8, 7, 4, 0, 1, 2, 4, 4, 5, 8, 8, 7, 8, 5, 1, 2, 0, 0, 8, 6, 8, 7, 8, 0, 6, 2, 1, 1, 8, 8, 7, 7, 8, 0, 1, 7, 2, 2, 8, 8, 8, 7, 8, 0, 1, 2, 8, 0, 9, 9, 9, 7, 9, 0, 1, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2329_valid : lpqSparseCertificateCheck lpqOrder10Cert2329 = true := by
  decide +kernel

theorem lpqOrder10Cert2329_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2329 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2329_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2329.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2329 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2329 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2329 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2329 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2329 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2329 lpqOrder10Cert2329_semantic_valid) s

theorem lpqOrder10Cert2329_real_primal_bound (x : Fin lpqOrder10Cert2329.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2329 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2329 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2329 lpqOrder10Cert2329_valid x h

def lpqOrder10Cert2330 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5825,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 2, 0, 0, 8, 1, 8, 9, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 1, 2, 2, 3, 9, 9, 7, 3, 9, 0, 1, 3, 2, 3, 8, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 8, 8, 9, 8, 5, 1, 2, 0, 0, 8, 6, 8, 9, 8, 0, 6, 2, 1, 1, 8, 8, 7, 7, 8, 0, 1, 7, 2, 3, 8, 8, 8, 9, 8, 0, 1, 2, 8, 0, 9, 9, 8, 9, 9, 0, 1, 3, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2330_valid : lpqSparseCertificateCheck lpqOrder10Cert2330 = true := by
  decide +kernel

theorem lpqOrder10Cert2330_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2330 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2330_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2330.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2330 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2330 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2330 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2330 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2330 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2330 lpqOrder10Cert2330_semantic_valid) s

theorem lpqOrder10Cert2330_real_primal_bound (x : Fin lpqOrder10Cert2330.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2330 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2330 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2330 lpqOrder10Cert2330_valid x h

def lpqOrder10Cert2331 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5826,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 2, 0, 0, 8, 1, 8, 9, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 1, 2, 2, 2, 9, 9, 7, 3, 9, 0, 1, 3, 2, 3, 8, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 8, 8, 9, 8, 5, 1, 2, 0, 0, 8, 6, 8, 9, 8, 0, 6, 2, 1, 1, 8, 8, 7, 7, 8, 0, 1, 7, 2, 2, 8, 8, 8, 9, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2331_valid : lpqSparseCertificateCheck lpqOrder10Cert2331 = true := by
  decide +kernel

theorem lpqOrder10Cert2331_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2331 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2331_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2331.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2331 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2331 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2331 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2331 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2331 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2331 lpqOrder10Cert2331_semantic_valid) s

theorem lpqOrder10Cert2331_real_primal_bound (x : Fin lpqOrder10Cert2331.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2331 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2331 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2331 lpqOrder10Cert2331_valid x h

def lpqOrder10Cert2332 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5836,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 2, 8, 1, 8, 8, 9, 0, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 3, 3, 8, 8, 9, 9, 4, 0, 1, 2, 2, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 2, 8, 6, 8, 8, 9, 0, 6, 2, 1, 2, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 2, 8, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2332_valid : lpqSparseCertificateCheck lpqOrder10Cert2332 = true := by
  decide +kernel

theorem lpqOrder10Cert2332_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2332 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2332_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2332.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2332 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2332 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2332 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2332 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2332 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2332 lpqOrder10Cert2332_semantic_valid) s

theorem lpqOrder10Cert2332_real_primal_bound (x : Fin lpqOrder10Cert2332.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2332 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2332 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2332 lpqOrder10Cert2332_valid x h

def lpqOrder10Cert2333 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5837,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 1, 3, 5, 1, 3, 2, 0, 4, 4, 2, 3, 1, 5, 1, 3, 4, 4, 0, 2, 2, 5, 5, 1, 3, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 5, 3, 0, 4, 6, 2, 4, 3, 1, 5, 5, 3, 4, 0, 6, 2, 4, 5, 5, 1, 1, 3, 6, 6, 0, 4, 2, 1, 1, 3, 3, 1, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 9, 9, 8, 0, 1, 2, 0, 4, 8, 1, 9, 9, 8, 0, 1, 2, 1, 4, 8, 8, 2, 7, 9, 0, 1, 2, 4, 2, 8, 8, 7, 3, 9, 0, 1, 3, 4, 3, 8, 8, 9, 9, 4, 0, 1, 2, 4, 4, 5, 8, 9, 9, 8, 5, 1, 2, 0, 4, 8, 6, 9, 9, 8, 0, 6, 2, 1, 4, 8, 8, 7, 7, 9, 0, 1, 7, 4, 2, 8, 8, 9, 9, 8, 0, 1, 2, 8, 4, 8, 8, 9, 9, 9, 0, 1, 2, 4, 9],
  demands := [(0, 2), (0, 3), (1, 2), (1, 3), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (326, ((73 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2333_valid : lpqSparseCertificateCheck lpqOrder10Cert2333 = true := by
  decide +kernel

theorem lpqOrder10Cert2333_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2333 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2333_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2333.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2333 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2333 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2333 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2333 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2333 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2333 lpqOrder10Cert2333_semantic_valid) s

theorem lpqOrder10Cert2333_real_primal_bound (x : Fin lpqOrder10Cert2333.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2333 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2333 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2333 lpqOrder10Cert2333_valid x h

def lpqOrder10Cert2334 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5838,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 3, 5, 3, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 2, 0, 2, 8, 1, 8, 7, 8, 0, 1, 2, 1, 2, 8, 8, 2, 7, 8, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 2, 3, 8, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 8, 8, 7, 8, 5, 1, 2, 0, 2, 8, 6, 8, 7, 8, 0, 6, 2, 1, 2, 8, 8, 7, 7, 8, 0, 1, 7, 2, 2, 8, 8, 8, 7, 8, 0, 1, 2, 8, 2, 8, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 3), (1, 3), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (326, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2334_valid : lpqSparseCertificateCheck lpqOrder10Cert2334 = true := by
  decide +kernel

theorem lpqOrder10Cert2334_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2334 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2334_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2334.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2334 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2334 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2334 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2334 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2334 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2334 lpqOrder10Cert2334_semantic_valid) s

theorem lpqOrder10Cert2334_real_primal_bound (x : Fin lpqOrder10Cert2334.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2334 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2334 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2334 lpqOrder10Cert2334_valid x h

def lpqOrder10Cert2335 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5841,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 2, 2, 0, 9, 1, 9, 9, 9, 0, 1, 2, 2, 1, 9, 9, 2, 7, 8, 0, 1, 2, 2, 2, 9, 9, 7, 3, 8, 0, 1, 3, 3, 3, 9, 9, 8, 8, 4, 0, 1, 2, 4, 4, 5, 9, 9, 9, 9, 5, 1, 2, 2, 0, 9, 6, 9, 9, 9, 0, 6, 2, 2, 1, 9, 9, 7, 7, 8, 0, 1, 7, 2, 2, 9, 9, 8, 8, 8, 0, 1, 2, 8, 2, 9, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2335_valid : lpqSparseCertificateCheck lpqOrder10Cert2335 = true := by
  decide +kernel

theorem lpqOrder10Cert2335_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2335 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2335_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2335.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2335 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2335 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2335 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2335 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2335 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2335 lpqOrder10Cert2335_semantic_valid) s

theorem lpqOrder10Cert2335_real_primal_bound (x : Fin lpqOrder10Cert2335.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2335 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2335 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2335 lpqOrder10Cert2335_valid x h

def lpqOrder10Cert2336 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5842,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 4, 4, 4, 6, 1, 3, 5, 3, 2, 4, 0, 4, 4, 6, 3, 1, 5, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 4, 6, 6, 2, 2, 0, 5, 5, 1, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 1, 3, 1, 3, 3, 5, 2, 0, 4, 2, 3, 5, 5, 1, 1, 1, 4, 4, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 8, 0, 0, 3, 0, 6, 1, 7, 9, 9, 8, 1, 0, 3, 0, 7, 6, 2, 9, 9, 8, 0, 2, 3, 0, 9, 6, 7, 3, 8, 8, 0, 0, 3, 3, 9, 6, 7, 8, 4, 8, 0, 0, 4, 4, 9, 6, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 9, 9, 8, 6, 0, 3, 0, 7, 6, 7, 9, 9, 8, 0, 7, 3, 0, 9, 6, 7, 8, 8, 8, 0, 0, 8, 3, 9, 6, 7, 9, 9, 8, 0, 0, 3, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (412, ((73 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((123 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2336_valid : lpqSparseCertificateCheck lpqOrder10Cert2336 = true := by
  decide +kernel

theorem lpqOrder10Cert2336_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2336 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2336_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2336.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2336 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2336 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2336 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2336 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2336 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2336 lpqOrder10Cert2336_semantic_valid) s

theorem lpqOrder10Cert2336_real_primal_bound (x : Fin lpqOrder10Cert2336.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2336 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2336 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2336 lpqOrder10Cert2336_valid x h

def lpqOrder10Cert2337 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5845,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 0, 0, 0, 7, 6, 2, 8, 8, 8, 0, 2, 0, 0, 8, 6, 7, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (3, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2337_valid : lpqSparseCertificateCheck lpqOrder10Cert2337 = true := by
  decide +kernel

theorem lpqOrder10Cert2337_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2337 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2337_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2337.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2337 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2337 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2337 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2337 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2337 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2337 lpqOrder10Cert2337_semantic_valid) s

theorem lpqOrder10Cert2337_real_primal_bound (x : Fin lpqOrder10Cert2337.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2337 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2337 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2337 lpqOrder10Cert2337_valid x h

def lpqOrder10Cert2338 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5846,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 3, 3, 9, 8, 9, 9, 4, 0, 1, 2, 0, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 0, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 8, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(1, 4), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2338_valid : lpqSparseCertificateCheck lpqOrder10Cert2338 = true := by
  decide +kernel

theorem lpqOrder10Cert2338_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2338 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2338_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2338.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2338 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2338 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2338 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2338 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2338 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2338 lpqOrder10Cert2338_semantic_valid) s

theorem lpqOrder10Cert2338_real_primal_bound (x : Fin lpqOrder10Cert2338.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2338 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2338 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2338 lpqOrder10Cert2338_valid x h

def lpqOrder10Cert2339 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5847,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 2, 0, 0, 8, 1, 8, 9, 8, 0, 1, 2, 1, 0, 8, 8, 2, 7, 8, 0, 1, 2, 2, 2, 9, 8, 7, 3, 9, 0, 1, 3, 2, 3, 8, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 8, 8, 9, 8, 5, 1, 2, 0, 0, 8, 6, 8, 9, 8, 0, 6, 2, 1, 0, 8, 8, 7, 7, 8, 0, 1, 7, 2, 2, 8, 8, 8, 9, 8, 0, 1, 2, 8, 0, 9, 8, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(1, 3), (5, 6), (5, 7), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2339_valid : lpqSparseCertificateCheck lpqOrder10Cert2339 = true := by
  decide +kernel

theorem lpqOrder10Cert2339_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2339 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2339_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2339.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2339 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2339 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2339 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2339 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2339 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2339 lpqOrder10Cert2339_semantic_valid) s

theorem lpqOrder10Cert2339_real_primal_bound (x : Fin lpqOrder10Cert2339.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2339 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2339 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2339 lpqOrder10Cert2339_valid x h

def lpqOrder10Cert2340 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5849,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 4, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 8, 0, 1, 2, 0, 2, 8, 1, 9, 9, 9, 0, 1, 2, 2, 1, 8, 9, 2, 7, 8, 0, 1, 2, 2, 2, 8, 9, 7, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 1, 2, 4, 4, 5, 9, 8, 8, 8, 5, 1, 2, 0, 2, 8, 6, 9, 9, 9, 0, 6, 2, 2, 1, 8, 9, 7, 7, 8, 0, 1, 7, 2, 2, 8, 9, 8, 8, 8, 0, 1, 2, 8, 2, 8, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((49 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (49, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2340_valid : lpqSparseCertificateCheck lpqOrder10Cert2340 = true := by
  decide +kernel

theorem lpqOrder10Cert2340_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2340 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2340_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2340.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2340 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2340 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2340 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2340 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2340 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2340 lpqOrder10Cert2340_semantic_valid) s

theorem lpqOrder10Cert2340_real_primal_bound (x : Fin lpqOrder10Cert2340.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2340 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2340 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2340 lpqOrder10Cert2340_valid x h

def lpqOrder10Cert2341 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5850,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 8, 0, 1, 2, 0, 0, 9, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 8, 0, 1, 2, 2, 2, 8, 9, 7, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 1, 2, 4, 4, 5, 9, 8, 8, 8, 5, 1, 2, 0, 0, 9, 6, 9, 9, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 8, 0, 1, 7, 2, 2, 8, 9, 8, 8, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2341_valid : lpqSparseCertificateCheck lpqOrder10Cert2341 = true := by
  decide +kernel

theorem lpqOrder10Cert2341_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2341 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2341_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2341.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2341 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2341 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2341 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2341 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2341 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2341 lpqOrder10Cert2341_semantic_valid) s

theorem lpqOrder10Cert2341_real_primal_bound (x : Fin lpqOrder10Cert2341.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2341 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2341 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2341 lpqOrder10Cert2341_valid x h

def lpqOrder10Cert2342 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5855,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 2, 0, 0, 8, 1, 8, 8, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 1, 2, 2, 2, 8, 8, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 8, 8, 8, 5, 1, 2, 0, 0, 8, 6, 8, 8, 8, 0, 6, 2, 1, 1, 8, 8, 7, 7, 8, 0, 1, 7, 2, 2, 8, 8, 8, 8, 8, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2342_valid : lpqSparseCertificateCheck lpqOrder10Cert2342 = true := by
  decide +kernel

theorem lpqOrder10Cert2342_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2342 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2342_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2342.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2342 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2342 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2342 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2342 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2342 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2342 lpqOrder10Cert2342_semantic_valid) s

theorem lpqOrder10Cert2342_real_primal_bound (x : Fin lpqOrder10Cert2342.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2342 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2342 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2342 lpqOrder10Cert2342_valid x h

def lpqOrder10Cert2343 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5864,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 4, 4, 6, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 4, 2, 6, 2, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 5, 2, 0, 4, 2, 3, 1, 5, 1, 1, 1, 2, 4, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 8, 0, 0, 1, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 0, 7, 6, 2, 9, 9, 8, 0, 2, 1, 0, 9, 8, 7, 3, 8, 8, 1, 0, 3, 3, 9, 8, 7, 8, 4, 8, 1, 0, 4, 4, 6, 8, 7, 8, 8, 5, 1, 0, 5, 3, 6, 6, 7, 9, 9, 8, 6, 0, 1, 0, 7, 6, 7, 9, 9, 8, 0, 7, 1, 0, 6, 8, 7, 8, 8, 8, 1, 0, 8, 3, 9, 6, 7, 9, 9, 8, 0, 0, 3, 9],
  demands := [(0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (66, ((24 : ℚ) / (1 : ℚ))), (413, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2343_valid : lpqSparseCertificateCheck lpqOrder10Cert2343 = true := by
  decide +kernel

theorem lpqOrder10Cert2343_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2343 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2343_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2343.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2343 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2343 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2343 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2343 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2343 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2343 lpqOrder10Cert2343_semantic_valid) s

theorem lpqOrder10Cert2343_real_primal_bound (x : Fin lpqOrder10Cert2343.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2343 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2343 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2343 lpqOrder10Cert2343_valid x h

def lpqOrder10Cert2344 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5867,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 9, 8, 8, 3, 8, 9, 1, 2, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 3, 9, 6, 7, 9, 8, 5, 0, 0, 3, 5, 6, 6, 7, 9, 8, 9, 6, 0, 1, 0, 7, 6, 7, 9, 8, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 3, 9, 6, 7, 9, 8, 9, 0, 0, 3, 9],
  demands := [(0, 4), (1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2344_valid : lpqSparseCertificateCheck lpqOrder10Cert2344 = true := by
  decide +kernel

theorem lpqOrder10Cert2344_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2344 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2344_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2344.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2344 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2344 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2344 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2344 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2344 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2344 lpqOrder10Cert2344_semantic_valid) s

theorem lpqOrder10Cert2344_real_primal_bound (x : Fin lpqOrder10Cert2344.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2344 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2344 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2344 lpqOrder10Cert2344_valid x h

def lpqOrder10Cert2345 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5868,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 8, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 8, 8, 8, 0, 2, 2, 0, 9, 8, 8, 3, 8, 8, 1, 2, 3, 3, 9, 8, 8, 8, 4, 8, 1, 2, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 3, 6, 6, 7, 9, 9, 8, 6, 0, 1, 0, 7, 6, 7, 9, 9, 8, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 3, 9, 6, 7, 9, 9, 8, 0, 0, 3, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2345_valid : lpqSparseCertificateCheck lpqOrder10Cert2345 = true := by
  decide +kernel

theorem lpqOrder10Cert2345_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2345 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2345_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2345.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2345 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2345 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2345 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2345 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2345 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2345 lpqOrder10Cert2345_semantic_valid) s

theorem lpqOrder10Cert2345_real_primal_bound (x : Fin lpqOrder10Cert2345.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2345 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2345 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2345 lpqOrder10Cert2345_valid x h

def lpqOrder10Cert2346 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5869,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 0, 0, 7, 1, 7, 8, 8, 9, 0, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 0, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 9, 7, 8, 8, 5, 0, 0, 0, 5, 6, 7, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 8, 8, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2346_valid : lpqSparseCertificateCheck lpqOrder10Cert2346 = true := by
  decide +kernel

theorem lpqOrder10Cert2346_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2346 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2346_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2346.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2346 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2346 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2346 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2346 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2346 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2346 lpqOrder10Cert2346_semantic_valid) s

theorem lpqOrder10Cert2346_real_primal_bound (x : Fin lpqOrder10Cert2346.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2346 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2346 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2346 lpqOrder10Cert2346_valid x h

def lpqOrder10Cert2347 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5873,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 0, 7, 6, 2, 8, 8, 8, 0, 2, 0, 0, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2347_valid : lpqSparseCertificateCheck lpqOrder10Cert2347 = true := by
  decide +kernel

theorem lpqOrder10Cert2347_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2347 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2347_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2347.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2347 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2347 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2347 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2347 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2347 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2347 lpqOrder10Cert2347_semantic_valid) s

theorem lpqOrder10Cert2347_real_primal_bound (x : Fin lpqOrder10Cert2347.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2347 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2347 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2347 lpqOrder10Cert2347_valid x h

def lpqOrder10Cert2348 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5876,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 6, 7, 8, 4, 9, 0, 0, 0, 4, 9, 6, 7, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 6, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 7, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2348_valid : lpqSparseCertificateCheck lpqOrder10Cert2348 = true := by
  decide +kernel

theorem lpqOrder10Cert2348_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2348 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2348_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2348.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2348 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2348 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2348 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2348 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2348 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2348 lpqOrder10Cert2348_semantic_valid) s

theorem lpqOrder10Cert2348_real_primal_bound (x : Fin lpqOrder10Cert2348.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2348 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2348 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2348 lpqOrder10Cert2348_valid x h

def lpqOrder10Cert2349 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5877,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2349_valid : lpqSparseCertificateCheck lpqOrder10Cert2349 = true := by
  decide +kernel

theorem lpqOrder10Cert2349_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2349 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2349_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2349.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2349 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2349 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2349 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2349 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2349 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2349 lpqOrder10Cert2349_semantic_valid) s

theorem lpqOrder10Cert2349_real_primal_bound (x : Fin lpqOrder10Cert2349.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2349 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2349 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2349 lpqOrder10Cert2349_valid x h

def lpqOrder10Cert2350 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5878,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 8, 8, 8, 0, 2, 2, 0, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2350_valid : lpqSparseCertificateCheck lpqOrder10Cert2350 = true := by
  decide +kernel

theorem lpqOrder10Cert2350_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2350 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2350_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2350.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2350 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2350 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2350 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2350 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2350 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2350 lpqOrder10Cert2350_semantic_valid) s

theorem lpqOrder10Cert2350_real_primal_bound (x : Fin lpqOrder10Cert2350.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2350 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2350 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2350 lpqOrder10Cert2350_valid x h

def lpqOrder10Cert2351 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5884,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 3, 3, 3, 6, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 2, 0, 7, 1, 8, 8, 8, 0, 1, 2, 1, 3, 7, 8, 2, 8, 8, 0, 1, 2, 2, 0, 9, 8, 8, 3, 8, 0, 1, 2, 3, 3, 9, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 7, 9, 9, 5, 1, 0, 2, 0, 7, 6, 8, 8, 8, 0, 6, 2, 1, 3, 7, 8, 7, 9, 9, 0, 1, 7, 2, 0, 7, 8, 8, 8, 8, 0, 1, 2, 8, 3, 9, 8, 7, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 1), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2351_valid : lpqSparseCertificateCheck lpqOrder10Cert2351 = true := by
  decide +kernel

theorem lpqOrder10Cert2351_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2351 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2351_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2351.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2351 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2351 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2351 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2351 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2351 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2351 lpqOrder10Cert2351_semantic_valid) s

theorem lpqOrder10Cert2351_real_primal_bound (x : Fin lpqOrder10Cert2351.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2351 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2351 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2351 lpqOrder10Cert2351_valid x h

end Erdos23
