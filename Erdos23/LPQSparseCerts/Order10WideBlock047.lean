module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2256 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5436,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 0, 1, 0, 2, 0, 9, 1, 9, 9, 9, 0, 1, 0, 2, 1, 7, 9, 2, 8, 8, 0, 1, 2, 2, 2, 9, 9, 8, 3, 8, 0, 1, 2, 3, 3, 9, 9, 8, 8, 4, 0, 1, 2, 4, 4, 5, 9, 7, 9, 9, 5, 1, 0, 2, 0, 9, 6, 9, 9, 9, 0, 6, 0, 2, 1, 7, 9, 7, 9, 9, 0, 1, 7, 2, 0, 7, 9, 8, 8, 8, 0, 1, 2, 8, 2, 9, 9, 9, 9, 9, 0, 1, 0, 2, 9],
  demands := [(5, 6), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2256_valid : lpqSparseCertificateCheck lpqOrder10Cert2256 = true := by
  decide +kernel

theorem lpqOrder10Cert2256_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2256 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2256_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2256.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2256 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2256 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2256 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2256 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2256 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2256 lpqOrder10Cert2256_semantic_valid) s

theorem lpqOrder10Cert2256_real_primal_bound (x : Fin lpqOrder10Cert2256.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2256 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2256 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2256 lpqOrder10Cert2256_valid x h

def lpqOrder10Cert2257 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5445,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 4, 2, 4, 4, 1, 3, 3, 1, 2, 4, 0, 4, 6, 6, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 4, 4, 6, 2, 0, 2, 5, 5, 1, 3, 4, 4, 6, 2, 2, 0, 5, 5, 1, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 2, 1, 3, 1, 3, 5, 5, 2, 0, 4, 2, 3, 3, 5, 1, 1, 1, 4, 4, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 8, 0, 0, 3, 0, 6, 1, 7, 9, 8, 8, 1, 0, 3, 1, 7, 6, 2, 9, 8, 8, 0, 2, 3, 0, 9, 9, 7, 3, 8, 8, 0, 0, 3, 3, 9, 9, 7, 8, 4, 8, 0, 0, 4, 3, 9, 9, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 9, 8, 8, 6, 0, 3, 0, 7, 6, 7, 9, 8, 8, 0, 7, 3, 0, 9, 9, 7, 8, 8, 8, 0, 0, 8, 3, 9, 9, 7, 9, 8, 8, 0, 0, 3, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(66, ((24 : ℚ) / (1 : ℚ))), (156, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2257_valid : lpqSparseCertificateCheck lpqOrder10Cert2257 = true := by
  decide +kernel

theorem lpqOrder10Cert2257_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2257 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2257_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2257.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2257 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2257 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2257 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2257 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2257 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2257 lpqOrder10Cert2257_semantic_valid) s

theorem lpqOrder10Cert2257_real_primal_bound (x : Fin lpqOrder10Cert2257.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2257 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2257 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2257 lpqOrder10Cert2257_valid x h

def lpqOrder10Cert2258 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5450,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 4, 4, 1, 3, 3, 1, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 3, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 9, 8, 8, 1, 0, 0, 1, 7, 6, 2, 8, 8, 8, 0, 2, 0, 0, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 0, 8, 6, 7, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 2), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (156, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2258_valid : lpqSparseCertificateCheck lpqOrder10Cert2258 = true := by
  decide +kernel

theorem lpqOrder10Cert2258_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2258 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2258_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2258.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2258 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2258 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2258 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2258 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2258 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2258 lpqOrder10Cert2258_semantic_valid) s

theorem lpqOrder10Cert2258_real_primal_bound (x : Fin lpqOrder10Cert2258.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2258 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2258 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2258 lpqOrder10Cert2258_valid x h

def lpqOrder10Cert2259 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5451,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 9, 9, 9, 0, 1, 2, 2, 1, 7, 9, 2, 8, 8, 0, 1, 2, 2, 2, 8, 9, 8, 3, 8, 0, 1, 0, 3, 3, 8, 9, 8, 8, 4, 0, 1, 0, 4, 4, 5, 9, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 9, 9, 9, 0, 6, 2, 2, 1, 7, 9, 7, 8, 8, 0, 1, 7, 0, 2, 8, 9, 8, 8, 8, 0, 1, 0, 8, 2, 7, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (5, 6), (5, 9), (6, 7), (6, 8)],
  weights := [25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2259_valid : lpqSparseCertificateCheck lpqOrder10Cert2259 = true := by
  decide +kernel

theorem lpqOrder10Cert2259_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2259 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2259_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2259.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2259 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2259 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2259 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2259 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2259 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2259 lpqOrder10Cert2259_semantic_valid) s

theorem lpqOrder10Cert2259_real_primal_bound (x : Fin lpqOrder10Cert2259.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2259 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2259 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2259 lpqOrder10Cert2259_valid x h

def lpqOrder10Cert2260 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5452,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 8, 8, 0, 1, 0, 0, 0, 9, 1, 9, 9, 9, 0, 1, 0, 0, 1, 7, 9, 2, 8, 8, 0, 1, 2, 2, 2, 8, 9, 8, 3, 8, 0, 1, 0, 3, 3, 8, 9, 8, 8, 4, 0, 1, 0, 4, 4, 5, 9, 7, 8, 8, 5, 1, 0, 0, 0, 9, 6, 9, 9, 9, 0, 6, 0, 0, 1, 7, 9, 7, 8, 8, 0, 1, 7, 0, 0, 8, 9, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2260_valid : lpqSparseCertificateCheck lpqOrder10Cert2260 = true := by
  decide +kernel

theorem lpqOrder10Cert2260_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2260 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2260_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2260.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2260 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2260 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2260 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2260 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2260 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2260 lpqOrder10Cert2260_semantic_valid) s

theorem lpqOrder10Cert2260_real_primal_bound (x : Fin lpqOrder10Cert2260.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2260 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2260 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2260 lpqOrder10Cert2260_valid x h

def lpqOrder10Cert2261 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5461,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 2, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 8, 9, 9, 9, 4, 0, 1, 2, 1, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 2, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 8, 8, 9, 0, 1, 0, 8, 1, 8, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 4), (5, 6), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2261_valid : lpqSparseCertificateCheck lpqOrder10Cert2261 = true := by
  decide +kernel

theorem lpqOrder10Cert2261_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2261 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2261_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2261.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2261 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2261 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2261 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2261 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2261 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2261 lpqOrder10Cert2261_semantic_valid) s

theorem lpqOrder10Cert2261_real_primal_bound (x : Fin lpqOrder10Cert2261.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2261 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2261 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2261 lpqOrder10Cert2261_valid x h

def lpqOrder10Cert2262 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5462,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 4, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 5, 3, 5, 5, 0, 6, 2, 4, 4, 5, 1, 3, 3, 3, 6, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 2, 2, 7, 1, 8, 8, 8, 0, 1, 2, 1, 1, 7, 8, 2, 8, 8, 0, 1, 2, 2, 2, 7, 8, 8, 3, 8, 0, 1, 2, 3, 3, 7, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 2, 2, 7, 6, 8, 8, 8, 0, 6, 2, 1, 1, 7, 8, 7, 8, 8, 0, 1, 7, 2, 2, 7, 8, 8, 8, 8, 0, 1, 2, 8, 1, 7, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 1), (0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2262_valid : lpqSparseCertificateCheck lpqOrder10Cert2262 = true := by
  decide +kernel

theorem lpqOrder10Cert2262_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2262 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2262_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2262.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2262 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2262 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2262 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2262 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2262 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2262 lpqOrder10Cert2262_semantic_valid) s

theorem lpqOrder10Cert2262_real_primal_bound (x : Fin lpqOrder10Cert2262.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2262 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2262 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2262 lpqOrder10Cert2262_valid x h

def lpqOrder10Cert2263 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5463,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 7, 9, 9, 0, 1, 0, 2, 0, 9, 1, 8, 8, 8, 0, 1, 2, 1, 1, 7, 8, 2, 8, 8, 0, 1, 2, 2, 2, 9, 8, 8, 3, 8, 0, 1, 2, 3, 3, 9, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 9, 7, 9, 9, 5, 1, 0, 2, 0, 9, 6, 8, 8, 8, 0, 6, 2, 1, 1, 7, 9, 7, 9, 9, 0, 1, 7, 2, 0, 9, 8, 8, 8, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2263_valid : lpqSparseCertificateCheck lpqOrder10Cert2263 = true := by
  decide +kernel

theorem lpqOrder10Cert2263_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2263 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2263_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2263.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2263 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2263 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2263 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2263 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2263 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2263 lpqOrder10Cert2263_semantic_valid) s

theorem lpqOrder10Cert2263_real_primal_bound (x : Fin lpqOrder10Cert2263.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2263 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2263 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2263 lpqOrder10Cert2263_valid x h

def lpqOrder10Cert2264 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5477,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 8, 0, 1, 0, 0, 0, 8, 1, 8, 8, 8, 0, 1, 0, 1, 1, 7, 8, 2, 8, 8, 0, 1, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 8, 8, 5, 1, 0, 0, 0, 8, 6, 8, 8, 8, 0, 6, 0, 1, 1, 7, 8, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 7)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2264_valid : lpqSparseCertificateCheck lpqOrder10Cert2264 = true := by
  decide +kernel

theorem lpqOrder10Cert2264_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2264 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2264_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2264.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2264 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2264 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2264 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2264 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2264 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2264 lpqOrder10Cert2264_semantic_valid) s

theorem lpqOrder10Cert2264_real_primal_bound (x : Fin lpqOrder10Cert2264.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2264 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2264 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2264 lpqOrder10Cert2264_valid x h

def lpqOrder10Cert2265 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5542,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 0, 9, 9, 9, 8, 4, 0, 1, 0, 0, 4, 5, 8, 7, 8, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 8, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2265_valid : lpqSparseCertificateCheck lpqOrder10Cert2265 = true := by
  decide +kernel

theorem lpqOrder10Cert2265_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2265 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2265_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2265.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2265 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2265 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2265 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2265 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2265 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2265 lpqOrder10Cert2265_semantic_valid) s

theorem lpqOrder10Cert2265_real_primal_bound (x : Fin lpqOrder10Cert2265.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2265 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2265 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2265 lpqOrder10Cert2265_valid x h

def lpqOrder10Cert2266 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5543,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 7, 8, 9, 0, 1, 1, 1, 0, 7, 7, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 0, 3, 3, 9, 7, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 7, 8, 9, 0, 6, 1, 1, 0, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 7, 8, 9, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 4), (5, 6), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2266_valid : lpqSparseCertificateCheck lpqOrder10Cert2266 = true := by
  decide +kernel

theorem lpqOrder10Cert2266_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2266 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2266_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2266.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2266 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2266 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2266 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2266 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2266 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2266 lpqOrder10Cert2266_semantic_valid) s

theorem lpqOrder10Cert2266_real_primal_bound (x : Fin lpqOrder10Cert2266.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2266 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2266 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2266 lpqOrder10Cert2266_valid x h

def lpqOrder10Cert2267 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5544,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 7, 8, 9, 0, 1, 1, 1, 1, 7, 7, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 0, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 7, 8, 9, 0, 6, 1, 1, 1, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 7, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2267_valid : lpqSparseCertificateCheck lpqOrder10Cert2267 = true := by
  decide +kernel

theorem lpqOrder10Cert2267_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2267 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2267_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2267.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2267 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2267 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2267 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2267 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2267 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2267 lpqOrder10Cert2267_semantic_valid) s

theorem lpqOrder10Cert2267_real_primal_bound (x : Fin lpqOrder10Cert2267.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2267 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2267 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2267 lpqOrder10Cert2267_valid x h

def lpqOrder10Cert2268 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5551,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 7, 8, 9, 0, 1, 1, 1, 1, 7, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 0, 9, 9, 9, 8, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 7, 8, 9, 0, 6, 1, 1, 1, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 8, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2268_valid : lpqSparseCertificateCheck lpqOrder10Cert2268 = true := by
  decide +kernel

theorem lpqOrder10Cert2268_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2268 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2268_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2268.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2268 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2268 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2268 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2268 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2268 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2268 lpqOrder10Cert2268_semantic_valid) s

theorem lpqOrder10Cert2268_real_primal_bound (x : Fin lpqOrder10Cert2268.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2268 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2268 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2268 lpqOrder10Cert2268_valid x h

def lpqOrder10Cert2269 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5552,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 7, 8, 9, 0, 1, 1, 1, 1, 7, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 7, 8, 9, 0, 6, 1, 1, 1, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2269_valid : lpqSparseCertificateCheck lpqOrder10Cert2269 = true := by
  decide +kernel

theorem lpqOrder10Cert2269_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2269 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2269_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2269.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2269 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2269 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2269 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2269 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2269 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2269 lpqOrder10Cert2269_semantic_valid) s

theorem lpqOrder10Cert2269_real_primal_bound (x : Fin lpqOrder10Cert2269.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2269 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2269 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2269 lpqOrder10Cert2269_valid x h

def lpqOrder10Cert2270 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5561,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 7, 8, 9, 0, 9, 0, 0, 5, 7, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 0, 1, 2, 2, 7, 8, 8, 8, 3, 9, 0, 1, 0, 3, 8, 5, 6, 7, 8, 4, 9, 9, 9, 9, 4, 5, 7, 7, 8, 9, 5, 9, 0, 0, 5, 7, 6, 7, 8, 9, 9, 6, 1, 1, 6, 7, 7, 7, 8, 9, 0, 1, 7, 0, 7, 8, 8, 8, 8, 9, 0, 1, 0, 8, 8, 5, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2270_valid : lpqSparseCertificateCheck lpqOrder10Cert2270 = true := by
  decide +kernel

theorem lpqOrder10Cert2270_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2270 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2270_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2270.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2270 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2270 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2270 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2270 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2270 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2270 lpqOrder10Cert2270_semantic_valid) s

theorem lpqOrder10Cert2270_real_primal_bound (x : Fin lpqOrder10Cert2270.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2270 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2270 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2270 lpqOrder10Cert2270_valid x h

def lpqOrder10Cert2271 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5562,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 7, 8, 9, 0, 1, 1, 1, 1, 7, 7, 2, 8, 9, 0, 1, 2, 2, 0, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 9, 7, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 7, 8, 9, 0, 6, 1, 1, 1, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(2, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2271_valid : lpqSparseCertificateCheck lpqOrder10Cert2271 = true := by
  decide +kernel

theorem lpqOrder10Cert2271_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2271 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2271_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2271.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2271 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2271 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2271 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2271 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2271 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2271 lpqOrder10Cert2271_semantic_valid) s

theorem lpqOrder10Cert2271_real_primal_bound (x : Fin lpqOrder10Cert2271.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2271 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2271 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2271 lpqOrder10Cert2271_valid x h

def lpqOrder10Cert2272 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5563,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2272_valid : lpqSparseCertificateCheck lpqOrder10Cert2272 = true := by
  decide +kernel

theorem lpqOrder10Cert2272_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2272 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2272_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2272.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2272 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2272 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2272 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2272 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2272 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2272 lpqOrder10Cert2272_semantic_valid) s

theorem lpqOrder10Cert2272_real_primal_bound (x : Fin lpqOrder10Cert2272.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2272 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2272 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2272 lpqOrder10Cert2272_valid x h

def lpqOrder10Cert2273 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5571,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 7, 9, 9, 0, 1, 1, 0, 1, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 9, 8, 3, 8, 0, 1, 0, 3, 3, 8, 9, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 7, 9, 9, 0, 6, 1, 0, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 7, 8, 8, 8, 0, 1, 0, 8, 2, 7, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 6), (5, 9), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2273_valid : lpqSparseCertificateCheck lpqOrder10Cert2273 = true := by
  decide +kernel

theorem lpqOrder10Cert2273_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2273 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2273_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2273.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2273 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2273 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2273 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2273 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2273 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2273 lpqOrder10Cert2273_semantic_valid) s

theorem lpqOrder10Cert2273_real_primal_bound (x : Fin lpqOrder10Cert2273.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2273 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2273 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2273 lpqOrder10Cert2273_valid x h

def lpqOrder10Cert2274 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5572,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 9, 9, 0, 1, 1, 0, 1, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 9, 8, 3, 8, 0, 1, 0, 3, 3, 8, 9, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 9, 9, 0, 6, 1, 0, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6), (6, 8)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2274_valid : lpqSparseCertificateCheck lpqOrder10Cert2274 = true := by
  decide +kernel

theorem lpqOrder10Cert2274_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2274 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2274_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2274.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2274 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2274 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2274 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2274 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2274 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2274 lpqOrder10Cert2274_semantic_valid) s

theorem lpqOrder10Cert2274_real_primal_bound (x : Fin lpqOrder10Cert2274.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2274 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2274 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2274 lpqOrder10Cert2274_valid x h

def lpqOrder10Cert2275 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5584,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2275_valid : lpqSparseCertificateCheck lpqOrder10Cert2275 = true := by
  decide +kernel

theorem lpqOrder10Cert2275_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2275 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2275_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2275.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2275 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2275 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2275 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2275 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2275 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2275 lpqOrder10Cert2275_semantic_valid) s

theorem lpqOrder10Cert2275_real_primal_bound (x : Fin lpqOrder10Cert2275.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2275 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2275 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2275 lpqOrder10Cert2275_valid x h

def lpqOrder10Cert2276 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5665,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 2, 7, 1, 7, 8, 9, 0, 1, 1, 1, 2, 7, 7, 2, 9, 9, 0, 1, 2, 0, 2, 8, 8, 9, 3, 9, 0, 1, 0, 3, 3, 7, 7, 9, 9, 4, 0, 1, 2, 3, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 2, 7, 6, 7, 8, 9, 0, 6, 1, 1, 2, 7, 7, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 7, 8, 9, 0, 1, 0, 8, 3, 7, 7, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2276_valid : lpqSparseCertificateCheck lpqOrder10Cert2276 = true := by
  decide +kernel

theorem lpqOrder10Cert2276_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2276 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2276_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2276.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2276 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2276 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2276 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2276 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2276 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2276 lpqOrder10Cert2276_semantic_valid) s

theorem lpqOrder10Cert2276_real_primal_bound (x : Fin lpqOrder10Cert2276.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2276 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2276 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2276 lpqOrder10Cert2276_valid x h

def lpqOrder10Cert2277 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5666,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 7, 7, 8, 9, 0, 9, 0, 0, 5, 7, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 0, 1, 2, 2, 5, 8, 8, 8, 3, 9, 0, 1, 0, 3, 5, 5, 6, 7, 8, 4, 9, 9, 0, 0, 4, 5, 7, 7, 8, 9, 5, 9, 0, 0, 5, 7, 6, 7, 8, 9, 9, 6, 1, 1, 6, 7, 7, 7, 8, 9, 0, 1, 7, 0, 5, 8, 8, 8, 8, 9, 0, 1, 0, 8, 5, 5, 6, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2277_valid : lpqSparseCertificateCheck lpqOrder10Cert2277 = true := by
  decide +kernel

theorem lpqOrder10Cert2277_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2277 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2277_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2277.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2277 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2277 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2277 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2277 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2277 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2277 lpqOrder10Cert2277_semantic_valid) s

theorem lpqOrder10Cert2277_real_primal_bound (x : Fin lpqOrder10Cert2277.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2277 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2277 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2277 lpqOrder10Cert2277_valid x h

def lpqOrder10Cert2278 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5673,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 7, 7, 8, 9, 0, 9, 0, 0, 5, 7, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 0, 1, 2, 2, 8, 8, 8, 8, 3, 9, 0, 1, 0, 3, 8, 5, 6, 8, 8, 4, 9, 9, 0, 9, 4, 5, 7, 7, 8, 9, 5, 9, 0, 0, 5, 7, 6, 7, 8, 9, 9, 6, 1, 1, 6, 7, 7, 7, 8, 9, 0, 1, 7, 0, 5, 8, 8, 8, 8, 9, 0, 1, 0, 8, 8, 5, 6, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(4, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2278_valid : lpqSparseCertificateCheck lpqOrder10Cert2278 = true := by
  decide +kernel

theorem lpqOrder10Cert2278_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2278 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2278_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2278.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2278 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2278 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2278 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2278 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2278 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2278 lpqOrder10Cert2278_semantic_valid) s

theorem lpqOrder10Cert2278_real_primal_bound (x : Fin lpqOrder10Cert2278.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2278 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2278 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2278 lpqOrder10Cert2278_valid x h

def lpqOrder10Cert2279 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5684,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 4, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 3, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 7, 8, 8, 8, 1, 1, 6, 6, 7, 7, 2, 8, 8, 0, 1, 2, 5, 5, 5, 6, 7, 3, 8, 8, 8, 0, 3, 3, 5, 6, 7, 8, 4, 8, 8, 0, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 7, 8, 8, 8, 6, 1, 6, 6, 7, 7, 7, 8, 8, 0, 1, 7, 5, 5, 5, 6, 7, 8, 8, 8, 8, 0, 8, 3, 5, 6, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(2, 8), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2279_valid : lpqSparseCertificateCheck lpqOrder10Cert2279 = true := by
  decide +kernel

theorem lpqOrder10Cert2279_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2279 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2279_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2279.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2279 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2279 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2279 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2279 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2279 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2279 lpqOrder10Cert2279_semantic_valid) s

theorem lpqOrder10Cert2279_real_primal_bound (x : Fin lpqOrder10Cert2279.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2279 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2279 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2279 lpqOrder10Cert2279_valid x h

def lpqOrder10Cert2280 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5686,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 3, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 7, 8, 9, 0, 9, 0, 0, 5, 7, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 0, 1, 2, 2, 7, 8, 8, 8, 3, 9, 0, 1, 0, 3, 5, 5, 6, 7, 8, 4, 9, 9, 9, 0, 4, 5, 7, 7, 8, 9, 5, 9, 0, 0, 5, 7, 6, 7, 8, 9, 9, 6, 1, 1, 6, 7, 7, 7, 8, 9, 0, 1, 7, 0, 7, 8, 8, 8, 8, 9, 0, 1, 0, 8, 5, 5, 6, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 9), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2280_valid : lpqSparseCertificateCheck lpqOrder10Cert2280 = true := by
  decide +kernel

theorem lpqOrder10Cert2280_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2280 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2280_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2280.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2280 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2280 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2280 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2280 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2280 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2280 lpqOrder10Cert2280_semantic_valid) s

theorem lpqOrder10Cert2280_real_primal_bound (x : Fin lpqOrder10Cert2280.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2280 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2280 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2280 lpqOrder10Cert2280_valid x h

def lpqOrder10Cert2281 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5687,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 7, 8, 8, 8, 1, 1, 6, 6, 7, 7, 2, 9, 9, 0, 1, 2, 5, 7, 5, 6, 7, 3, 8, 8, 8, 9, 3, 3, 5, 6, 7, 8, 4, 8, 8, 9, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 7, 8, 8, 8, 6, 1, 6, 6, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 7, 8, 8, 8, 8, 9, 8, 3, 5, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2281_valid : lpqSparseCertificateCheck lpqOrder10Cert2281 = true := by
  decide +kernel

theorem lpqOrder10Cert2281_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2281 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2281_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2281.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2281 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2281 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2281 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2281 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2281 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2281 lpqOrder10Cert2281_semantic_valid) s

theorem lpqOrder10Cert2281_real_primal_bound (x : Fin lpqOrder10Cert2281.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2281 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2281 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2281 lpqOrder10Cert2281_valid x h

def lpqOrder10Cert2282 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5696,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 4, 4, 2, 4, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 2, 7, 1, 7, 8, 9, 0, 1, 1, 1, 2, 7, 7, 2, 8, 9, 0, 1, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 2, 7, 7, 9, 8, 4, 0, 1, 2, 2, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 2, 7, 6, 7, 8, 9, 0, 6, 1, 1, 2, 7, 7, 7, 8, 9, 0, 1, 7, 0, 2, 8, 8, 8, 8, 9, 0, 1, 0, 8, 2, 7, 7, 9, 8, 9, 0, 1, 2, 2, 9],
  demands := [(0, 4), (1, 4), (3, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2282_valid : lpqSparseCertificateCheck lpqOrder10Cert2282 = true := by
  decide +kernel

theorem lpqOrder10Cert2282_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2282 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2282_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2282.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2282 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2282 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2282 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2282 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2282 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2282 lpqOrder10Cert2282_semantic_valid) s

theorem lpqOrder10Cert2282_real_primal_bound (x : Fin lpqOrder10Cert2282.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2282 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2282 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2282 lpqOrder10Cert2282_valid x h

def lpqOrder10Cert2283 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5697,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 7, 8, 8, 0, 1, 1, 1, 2, 7, 7, 2, 9, 8, 0, 1, 2, 0, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 3, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 7, 8, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 7, 7, 9, 9, 8, 0, 1, 2, 3, 9],
  demands := [(2, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (258, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2283_valid : lpqSparseCertificateCheck lpqOrder10Cert2283 = true := by
  decide +kernel

theorem lpqOrder10Cert2283_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2283 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2283_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2283.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2283 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2283 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2283 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2283 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2283 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2283 lpqOrder10Cert2283_semantic_valid) s

theorem lpqOrder10Cert2283_real_primal_bound (x : Fin lpqOrder10Cert2283.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2283 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2283 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2283 lpqOrder10Cert2283_valid x h

def lpqOrder10Cert2284 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5698,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 5, 5, 4, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 3, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 7, 8, 8, 0, 1, 1, 0, 2, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 7, 8, 3, 8, 0, 1, 0, 3, 3, 8, 7, 8, 8, 4, 0, 1, 0, 4, 2, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 7, 8, 8, 0, 6, 1, 0, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 7, 8, 8, 8, 0, 1, 0, 8, 2, 7, 7, 9, 9, 8, 0, 1, 2, 2, 9],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2284_valid : lpqSparseCertificateCheck lpqOrder10Cert2284 = true := by
  decide +kernel

theorem lpqOrder10Cert2284_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2284 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2284_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2284.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2284 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2284 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2284 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2284 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2284 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2284 lpqOrder10Cert2284_semantic_valid) s

theorem lpqOrder10Cert2284_real_primal_bound (x : Fin lpqOrder10Cert2284.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2284 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2284 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2284 lpqOrder10Cert2284_valid x h

def lpqOrder10Cert2285 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5699,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 7, 8, 8, 0, 1, 1, 1, 2, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 2, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 7, 8, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 8, 8, 8, 0, 1, 0, 8, 2, 7, 7, 9, 9, 8, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2285_valid : lpqSparseCertificateCheck lpqOrder10Cert2285 = true := by
  decide +kernel

theorem lpqOrder10Cert2285_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2285 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2285_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2285.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2285 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2285 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2285 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2285 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2285 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2285 lpqOrder10Cert2285_semantic_valid) s

theorem lpqOrder10Cert2285_real_primal_bound (x : Fin lpqOrder10Cert2285.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2285 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2285 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2285 lpqOrder10Cert2285_valid x h

def lpqOrder10Cert2286 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5713,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 5, 3, 3, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 3, 3, 5, 6, 0, 4, 2, 4, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 2, 0, 7, 1, 8, 8, 9, 0, 1, 2, 1, 3, 7, 8, 2, 8, 9, 0, 1, 2, 2, 0, 9, 8, 8, 3, 9, 0, 1, 2, 3, 3, 9, 8, 7, 9, 4, 0, 1, 0, 3, 4, 5, 8, 7, 9, 9, 5, 1, 0, 2, 0, 7, 6, 8, 8, 9, 0, 6, 2, 1, 3, 7, 8, 7, 9, 9, 0, 1, 7, 2, 0, 7, 8, 8, 8, 9, 0, 1, 2, 8, 3, 9, 8, 7, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 1), (1, 4), (2, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(163, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2286_valid : lpqSparseCertificateCheck lpqOrder10Cert2286 = true := by
  decide +kernel

theorem lpqOrder10Cert2286_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2286 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2286_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2286.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2286 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2286 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2286 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2286 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2286 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2286 lpqOrder10Cert2286_semantic_valid) s

theorem lpqOrder10Cert2286_real_primal_bound (x : Fin lpqOrder10Cert2286.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2286 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2286 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2286 lpqOrder10Cert2286_valid x h

def lpqOrder10Cert2287 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5716,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 9), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 1, 1, 3, 3, 2, 4, 0, 2, 2, 1, 3, 3, 1, 3, 2, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 3, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 7, 7, 1, 7, 8, 9, 8, 1, 1, 6, 7, 7, 7, 2, 9, 9, 0, 1, 2, 5, 7, 5, 6, 7, 3, 9, 8, 8, 9, 3, 3, 7, 7, 7, 9, 4, 8, 8, 9, 3, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 7, 7, 6, 7, 8, 9, 8, 6, 1, 6, 7, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 7, 8, 9, 8, 8, 9, 8, 3, 7, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [(2, 8), (4, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2287_valid : lpqSparseCertificateCheck lpqOrder10Cert2287 = true := by
  decide +kernel

theorem lpqOrder10Cert2287_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2287 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2287_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2287.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2287 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2287 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2287 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2287 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2287 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2287 lpqOrder10Cert2287_semantic_valid) s

theorem lpqOrder10Cert2287_real_primal_bound (x : Fin lpqOrder10Cert2287.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2287 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2287 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2287 lpqOrder10Cert2287_valid x h

def lpqOrder10Cert2288 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5719,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 9), (5, 8), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 1, 1, 3, 3, 2, 4, 0, 2, 2, 1, 3, 3, 1, 3, 2, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 3, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 8, 0, 5, 7, 7, 1, 7, 8, 9, 8, 1, 1, 6, 7, 7, 7, 2, 8, 9, 0, 1, 2, 7, 7, 5, 6, 7, 3, 9, 8, 8, 8, 3, 3, 7, 7, 7, 9, 4, 8, 8, 9, 3, 4, 5, 7, 7, 8, 9, 5, 8, 0, 5, 7, 7, 6, 7, 8, 9, 8, 6, 1, 6, 7, 7, 7, 7, 8, 9, 0, 1, 7, 7, 7, 5, 6, 7, 8, 9, 8, 8, 8, 8, 3, 7, 7, 7, 9, 9, 8, 8, 9, 3, 9],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2288_valid : lpqSparseCertificateCheck lpqOrder10Cert2288 = true := by
  decide +kernel

theorem lpqOrder10Cert2288_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2288 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2288_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2288.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2288 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2288 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2288 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2288 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2288 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2288 lpqOrder10Cert2288_semantic_valid) s

theorem lpqOrder10Cert2288_real_primal_bound (x : Fin lpqOrder10Cert2288.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2288 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2288 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2288 lpqOrder10Cert2288_valid x h

def lpqOrder10Cert2289 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5725,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 3, 1, 2, 0, 2, 4, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 5, 3, 0, 4, 4, 4, 2, 3, 1, 3, 5, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 9, 0, 1, 2, 2, 0, 9, 1, 9, 7, 9, 0, 1, 2, 2, 1, 9, 9, 2, 7, 9, 0, 1, 2, 2, 2, 9, 9, 7, 3, 9, 0, 1, 3, 3, 2, 9, 9, 9, 7, 4, 0, 1, 2, 2, 4, 5, 9, 9, 7, 9, 5, 1, 2, 2, 0, 9, 6, 9, 7, 9, 0, 6, 2, 2, 1, 9, 9, 7, 7, 9, 0, 1, 7, 2, 2, 9, 9, 8, 8, 9, 0, 1, 2, 8, 2, 9, 9, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(198, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2289_valid : lpqSparseCertificateCheck lpqOrder10Cert2289 = true := by
  decide +kernel

theorem lpqOrder10Cert2289_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2289 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2289_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2289.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2289 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2289 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2289 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2289 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2289 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2289 lpqOrder10Cert2289_semantic_valid) s

theorem lpqOrder10Cert2289_real_primal_bound (x : Fin lpqOrder10Cert2289.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2289 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2289 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2289 lpqOrder10Cert2289_valid x h

def lpqOrder10Cert2290 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5728,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 2, 2, 0, 9, 1, 9, 9, 9, 0, 1, 2, 2, 1, 9, 9, 2, 7, 9, 0, 1, 2, 2, 2, 9, 9, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 2, 2, 4, 5, 9, 9, 9, 9, 5, 1, 2, 2, 0, 9, 6, 9, 9, 9, 0, 6, 2, 2, 1, 9, 9, 7, 7, 9, 0, 1, 7, 2, 2, 9, 9, 8, 8, 9, 0, 1, 2, 8, 2, 9, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2290_valid : lpqSparseCertificateCheck lpqOrder10Cert2290 = true := by
  decide +kernel

theorem lpqOrder10Cert2290_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2290 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2290_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2290.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2290 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2290 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2290 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2290 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2290 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2290 lpqOrder10Cert2290_semantic_valid) s

theorem lpqOrder10Cert2290_real_primal_bound (x : Fin lpqOrder10Cert2290.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2290 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2290 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2290 lpqOrder10Cert2290_valid x h

def lpqOrder10Cert2291 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5732,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 3, 5, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 5, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 2, 0, 0, 9, 1, 9, 8, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 1, 2, 2, 2, 8, 9, 7, 3, 9, 0, 1, 3, 3, 2, 9, 9, 9, 8, 4, 0, 1, 2, 0, 4, 5, 9, 8, 8, 9, 5, 1, 2, 0, 0, 9, 6, 9, 8, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 9, 0, 1, 7, 2, 2, 8, 9, 8, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 8, 9, 0, 1, 2, 0, 9],
  demands := [(1, 3), (3, 4), (5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (33, ((25 : ℚ) / (2 : ℚ))), (198, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2291_valid : lpqSparseCertificateCheck lpqOrder10Cert2291 = true := by
  decide +kernel

theorem lpqOrder10Cert2291_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2291 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2291_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2291.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2291 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2291 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2291 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2291 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2291 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2291 lpqOrder10Cert2291_semantic_valid) s

theorem lpqOrder10Cert2291_real_primal_bound (x : Fin lpqOrder10Cert2291.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2291 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2291 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2291 lpqOrder10Cert2291_valid x h

def lpqOrder10Cert2292 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5734,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 5, 3, 3, 5, 0, 6, 4, 2, 4, 5, 1, 3, 3, 3, 6, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 2, 0, 2, 8, 1, 9, 9, 9, 0, 1, 2, 2, 1, 8, 9, 2, 7, 9, 0, 1, 2, 2, 2, 8, 9, 7, 3, 9, 0, 1, 3, 3, 3, 8, 9, 9, 9, 4, 0, 1, 2, 2, 4, 5, 9, 8, 8, 9, 5, 1, 2, 0, 2, 8, 6, 9, 9, 9, 0, 6, 2, 2, 1, 8, 9, 7, 7, 9, 0, 1, 7, 2, 2, 8, 9, 8, 8, 9, 0, 1, 2, 8, 2, 8, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2292_valid : lpqSparseCertificateCheck lpqOrder10Cert2292 = true := by
  decide +kernel

theorem lpqOrder10Cert2292_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2292 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2292_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2292.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2292 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2292 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2292 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2292 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2292 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2292 lpqOrder10Cert2292_semantic_valid) s

theorem lpqOrder10Cert2292_real_primal_bound (x : Fin lpqOrder10Cert2292.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2292 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2292 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2292 lpqOrder10Cert2292_valid x h

def lpqOrder10Cert2293 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5735,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 2, 0, 0, 9, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 1, 2, 2, 2, 8, 9, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 2, 0, 4, 5, 9, 8, 8, 9, 5, 1, 2, 0, 0, 9, 6, 9, 9, 9, 0, 6, 2, 0, 1, 8, 9, 7, 7, 9, 0, 1, 7, 2, 2, 8, 9, 8, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2293_valid : lpqSparseCertificateCheck lpqOrder10Cert2293 = true := by
  decide +kernel

theorem lpqOrder10Cert2293_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2293 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2293_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2293.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2293 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2293 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2293 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2293 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2293 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2293 lpqOrder10Cert2293_semantic_valid) s

theorem lpqOrder10Cert2293_real_primal_bound (x : Fin lpqOrder10Cert2293.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2293 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2293 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2293 lpqOrder10Cert2293_valid x h

def lpqOrder10Cert2294 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5743,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 6, 2, 2, 5, 1, 5, 1, 3, 2, 6, 0, 4, 4, 3, 7, 1, 5, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 7, 3, 3, 6, 0, 6, 2, 4, 1, 5, 1, 3, 3, 2, 6, 0, 4, 2, 3, 1, 5, 1, 1, 4, 2, 4, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 9, 9, 0, 1, 0, 3, 0, 9, 1, 7, 8, 8, 0, 1, 0, 1, 3, 7, 8, 2, 9, 9, 0, 1, 2, 3, 0, 9, 8, 7, 3, 8, 0, 1, 0, 3, 3, 9, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 8, 7, 9, 9, 5, 1, 0, 3, 0, 9, 6, 7, 8, 8, 0, 6, 0, 1, 3, 7, 8, 7, 9, 9, 0, 1, 7, 3, 0, 9, 8, 7, 8, 8, 0, 1, 0, 8, 3, 9, 8, 7, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 1), (1, 2), (2, 3), (2, 4), (5, 6), (5, 8), (6, 7), (6, 9), (7, 8)],
  weights := [25, 49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(33, ((24 : ℚ) / (1 : ℚ))), (429, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2294_valid : lpqSparseCertificateCheck lpqOrder10Cert2294 = true := by
  decide +kernel

theorem lpqOrder10Cert2294_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2294 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2294_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2294.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2294 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2294 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2294 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2294 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2294 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2294 lpqOrder10Cert2294_semantic_valid) s

theorem lpqOrder10Cert2294_real_primal_bound (x : Fin lpqOrder10Cert2294.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2294 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2294 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2294 lpqOrder10Cert2294_valid x h

def lpqOrder10Cert2295 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5747,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 1, 4, 3, 1, 2, 3, 0, 3, 3, 2, 2, 1, 2, 4, 1, 2, 3, 0, 2, 3, 3, 4, 1, 1, 2, 2, 3, 2, 0, 3, 3, 4, 1, 1, 2, 3, 2, 3, 3, 0, 2, 3, 2, 4, 1, 1, 2, 3, 3, 2, 0, 3, 2, 2, 1, 4, 1, 4, 4, 3, 3, 0, 3, 5, 2, 3, 2, 1, 1, 2, 2, 3, 0, 2, 1, 1, 4, 1, 1, 4, 2, 5, 2, 0, 3, 2, 1, 2, 2, 1, 1, 2, 1, 3, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 9, 0, 5, 5, 1, 7, 7, 9, 9, 1, 9, 0, 1, 8, 9, 2, 7, 9, 9, 1, 2, 2, 7, 8, 9, 7, 3, 9, 9, 1, 3, 3, 7, 5, 9, 7, 7, 4, 9, 1, 9, 0, 4, 5, 9, 8, 8, 9, 5, 1, 9, 0, 5, 5, 6, 7, 7, 9, 9, 6, 9, 0, 1, 8, 9, 7, 7, 9, 9, 1, 7, 2, 7, 8, 9, 8, 8, 9, 0, 1, 2, 8, 5, 5, 9, 7, 7, 9, 9, 1, 9, 0, 9],
  demands := [(0, 6), (1, 8), (2, 6), (3, 6), (4, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(41, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2295_valid : lpqSparseCertificateCheck lpqOrder10Cert2295 = true := by
  decide +kernel

theorem lpqOrder10Cert2295_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2295 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2295_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2295.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2295 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2295 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2295 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2295 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2295 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2295 lpqOrder10Cert2295_semantic_valid) s

theorem lpqOrder10Cert2295_real_primal_bound (x : Fin lpqOrder10Cert2295.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2295 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2295 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2295 lpqOrder10Cert2295_valid x h

def lpqOrder10Cert2296 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5748,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (7, 9), (8, 9)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 1, 4, 3, 1, 2, 3, 0, 3, 3, 2, 2, 1, 2, 2, 1, 2, 3, 0, 2, 3, 3, 4, 1, 1, 2, 2, 3, 2, 0, 3, 3, 4, 1, 1, 2, 3, 2, 3, 3, 0, 2, 3, 2, 2, 1, 1, 2, 3, 3, 2, 0, 3, 2, 2, 1, 4, 1, 4, 4, 3, 3, 0, 3, 3, 2, 3, 2, 1, 1, 2, 2, 3, 0, 2, 1, 1, 2, 1, 1, 2, 2, 3, 2, 0, 1, 2, 1, 2, 2, 1, 1, 2, 1, 1, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 9, 0, 5, 5, 1, 7, 7, 9, 9, 1, 9, 9, 1, 8, 9, 2, 7, 9, 9, 1, 2, 2, 7, 8, 9, 7, 3, 9, 9, 1, 3, 3, 7, 5, 9, 7, 7, 4, 9, 1, 9, 9, 4, 5, 9, 8, 8, 9, 5, 1, 9, 0, 5, 5, 6, 7, 7, 9, 9, 6, 9, 9, 1, 8, 9, 7, 7, 9, 9, 1, 7, 2, 7, 8, 9, 8, 8, 9, 0, 1, 2, 8, 8, 5, 9, 7, 7, 9, 9, 1, 9, 9, 9],
  demands := [(0, 6), (2, 6), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2296_valid : lpqSparseCertificateCheck lpqOrder10Cert2296 = true := by
  decide +kernel

theorem lpqOrder10Cert2296_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2296 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2296_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2296.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2296 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2296 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2296 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2296 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2296 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2296 lpqOrder10Cert2296_semantic_valid) s

theorem lpqOrder10Cert2296_real_primal_bound (x : Fin lpqOrder10Cert2296.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2296 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2296 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2296 lpqOrder10Cert2296_valid x h

def lpqOrder10Cert2297 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5750,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 2, 0, 0, 8, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 2, 0, 4, 5, 8, 8, 8, 9, 5, 1, 2, 0, 0, 8, 6, 8, 8, 9, 0, 6, 2, 1, 1, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 8, 9, 0, 1, 2, 8, 0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9],
  demands := [(5, 6), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2297_valid : lpqSparseCertificateCheck lpqOrder10Cert2297 = true := by
  decide +kernel

theorem lpqOrder10Cert2297_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2297 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2297_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2297.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2297 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2297 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2297 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2297 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2297 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2297 lpqOrder10Cert2297_semantic_valid) s

theorem lpqOrder10Cert2297_real_primal_bound (x : Fin lpqOrder10Cert2297.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2297 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2297 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2297 lpqOrder10Cert2297_valid x h

def lpqOrder10Cert2298 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5755,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 4, 1, 5, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 3, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 5, 3, 5, 5, 0, 6, 2, 4, 4, 5, 1, 3, 3, 3, 6, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 9, 0, 1, 0, 2, 2, 7, 1, 8, 8, 9, 0, 1, 2, 1, 1, 7, 8, 2, 8, 9, 0, 1, 2, 2, 2, 7, 8, 8, 3, 9, 0, 1, 2, 3, 1, 7, 9, 9, 8, 4, 0, 1, 2, 1, 4, 5, 8, 7, 8, 9, 5, 1, 0, 2, 2, 7, 6, 8, 8, 9, 0, 6, 2, 1, 1, 7, 8, 7, 8, 9, 0, 1, 7, 2, 2, 7, 8, 8, 8, 9, 0, 1, 2, 8, 1, 7, 9, 9, 8, 9, 0, 1, 2, 1, 9],
  demands := [(0, 1), (0, 3), (0, 4), (3, 4), (5, 6), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(431, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ))), (4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2298_valid : lpqSparseCertificateCheck lpqOrder10Cert2298 = true := by
  decide +kernel

theorem lpqOrder10Cert2298_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2298 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2298_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2298.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2298 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2298 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2298 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2298 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2298 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2298 lpqOrder10Cert2298_semantic_valid) s

theorem lpqOrder10Cert2298_real_primal_bound (x : Fin lpqOrder10Cert2298.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2298 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2298 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2298 lpqOrder10Cert2298_valid x h

def lpqOrder10Cert2299 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5756,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 4, 3, 3, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 5, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 3, 7, 1, 7, 8, 8, 0, 1, 1, 1, 3, 7, 7, 2, 8, 8, 0, 1, 2, 0, 3, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 3, 7, 6, 7, 8, 8, 0, 6, 1, 1, 3, 7, 7, 7, 8, 8, 0, 1, 7, 0, 3, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 8, 8, 7, 9, 9, 0, 1, 0, 3, 9],
  demands := [(2, 3), (2, 4), (5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ))), (429, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2299_valid : lpqSparseCertificateCheck lpqOrder10Cert2299 = true := by
  decide +kernel

theorem lpqOrder10Cert2299_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2299 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2299_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2299.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2299 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2299 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2299 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2299 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2299 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2299 lpqOrder10Cert2299_semantic_valid) s

theorem lpqOrder10Cert2299_real_primal_bound (x : Fin lpqOrder10Cert2299.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2299 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2299 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2299 lpqOrder10Cert2299_valid x h

def lpqOrder10Cert2300 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5757,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0, 5, 5, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 3, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 3, 7, 1, 7, 8, 9, 0, 1, 1, 1, 3, 7, 7, 2, 8, 9, 0, 1, 2, 2, 3, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 8, 8, 8, 9, 4, 0, 1, 0, 3, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 3, 7, 6, 7, 8, 9, 0, 6, 1, 1, 3, 7, 7, 7, 8, 9, 0, 1, 7, 0, 3, 8, 8, 8, 8, 9, 0, 1, 0, 8, 3, 8, 8, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2300_valid : lpqSparseCertificateCheck lpqOrder10Cert2300 = true := by
  decide +kernel

theorem lpqOrder10Cert2300_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2300 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2300_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2300.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2300 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2300 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2300 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2300 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2300 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2300 lpqOrder10Cert2300_semantic_valid) s

theorem lpqOrder10Cert2300_real_primal_bound (x : Fin lpqOrder10Cert2300.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2300 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2300 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2300 lpqOrder10Cert2300_valid x h

def lpqOrder10Cert2301 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5758,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 4, 4, 3, 1, 1, 3, 5, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 5, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 5, 5, 4, 0, 2, 4, 6, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 3, 1, 1, 4, 6, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 3, 7, 1, 7, 8, 8, 0, 1, 1, 0, 3, 7, 7, 2, 8, 8, 0, 1, 2, 2, 3, 8, 7, 8, 3, 8, 0, 1, 0, 3, 3, 8, 7, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 3, 7, 6, 7, 8, 8, 0, 6, 1, 0, 3, 7, 7, 7, 8, 8, 0, 1, 7, 0, 3, 8, 7, 8, 8, 8, 0, 1, 0, 8, 3, 8, 7, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(1, 3), (1, 4), (5, 6), (5, 9), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (396, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (2 : ℚ)))],
  recordedValue := ((149 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2301_valid : lpqSparseCertificateCheck lpqOrder10Cert2301 = true := by
  decide +kernel

theorem lpqOrder10Cert2301_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2301 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2301_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2301.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2301 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2301 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2301 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2301 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2301 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2301 lpqOrder10Cert2301_semantic_valid) s

theorem lpqOrder10Cert2301_real_primal_bound (x : Fin lpqOrder10Cert2301.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2301 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2301 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2301 lpqOrder10Cert2301_valid x h

def lpqOrder10Cert2302 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5759,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 3, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 3, 7, 1, 7, 8, 8, 0, 1, 1, 1, 3, 7, 7, 2, 8, 8, 0, 1, 2, 2, 3, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 3, 7, 6, 7, 8, 8, 0, 6, 1, 1, 3, 7, 7, 7, 8, 8, 0, 1, 7, 0, 3, 8, 8, 8, 8, 8, 0, 1, 0, 8, 3, 8, 8, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (256, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2302_valid : lpqSparseCertificateCheck lpqOrder10Cert2302 = true := by
  decide +kernel

theorem lpqOrder10Cert2302_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2302 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2302_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2302.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2302 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2302 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2302 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2302 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2302 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2302 lpqOrder10Cert2302_semantic_valid) s

theorem lpqOrder10Cert2302_real_primal_bound (x : Fin lpqOrder10Cert2302.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2302 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2302 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2302 lpqOrder10Cert2302_valid x h

def lpqOrder10Cert2303 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5760,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 1, 0, 0, 1, 1, 0, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 1, 4, 3, 1, 2, 3, 0, 5, 5, 2, 2, 1, 6, 4, 1, 2, 5, 0, 2, 5, 3, 6, 1, 1, 4, 2, 5, 2, 0, 5, 3, 6, 1, 1, 4, 3, 2, 5, 5, 0, 2, 3, 6, 4, 1, 1, 2, 3, 3, 2, 0, 3, 4, 2, 1, 4, 1, 6, 6, 3, 3, 0, 7, 5, 2, 3, 6, 1, 1, 6, 4, 7, 0, 2, 5, 1, 4, 1, 1, 4, 2, 5, 2, 0, 3, 2, 1, 4, 4, 1, 1, 2, 5, 3, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 2, 0, 5, 5, 1, 8, 8, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 9, 0, 1, 2, 2, 5, 8, 9, 7, 3, 9, 0, 1, 3, 3, 5, 5, 9, 8, 8, 4, 9, 1, 2, 0, 4, 5, 9, 8, 8, 9, 5, 1, 2, 0, 5, 5, 6, 8, 8, 9, 9, 6, 2, 0, 1, 8, 9, 7, 7, 9, 0, 1, 7, 2, 5, 8, 9, 8, 8, 9, 0, 1, 2, 8, 5, 5, 9, 8, 8, 9, 9, 1, 2, 0, 9],
  demands := [(0, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (5, 7)],
  weights := [25, 49, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(313, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2303_valid : lpqSparseCertificateCheck lpqOrder10Cert2303 = true := by
  decide +kernel

theorem lpqOrder10Cert2303_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2303 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2303_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2303.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2303 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2303 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2303 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2303 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2303 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2303 lpqOrder10Cert2303_semantic_valid) s

theorem lpqOrder10Cert2303_real_primal_bound (x : Fin lpqOrder10Cert2303.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2303 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2303 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2303 lpqOrder10Cert2303_valid x h

end Erdos23
