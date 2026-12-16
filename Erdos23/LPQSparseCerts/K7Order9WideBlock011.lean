module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0528 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1304,
  edges := [(0, 4), (0, 5), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 4, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 6, 6, 0, 0, 1, 1, 1, 4, 1, 6, 6, 1, 1, 1, 1, 1, 4, 6, 2, 6, 1, 1, 2, 2, 2, 4, 6, 6, 3, 1, 1, 3, 3, 3, 4, 4, 6, 6, 4, 0, 1, 1, 1, 5, 5, 6, 6, 0, 5, 1, 1, 1, 4, 6, 6, 6, 1, 1, 6, 1, 1, 4, 7, 7, 7, 1, 1, 1, 7, 1, 4, 8, 8, 8, 1, 1, 1, 1, 8],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0528_valid : lpqSparseCertificateCheck lpqK7Order9Cert0528 = true := by
  decide +kernel

theorem lpqK7Order9Cert0528_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0528 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0528_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0528.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0528 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0528 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0528 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0528 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0528 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0528 lpqK7Order9Cert0528_semantic_valid) s

theorem lpqK7Order9Cert0528_real_primal_bound (x : Fin lpqK7Order9Cert0528.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0528 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0528 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0528 lpqK7Order9Cert0528_valid x h

def lpqK7Order9Cert0529 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1305,
  edges := [(0, 1), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 1, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 0, 3, 3, 1, 1, 2, 2, 2, 2, 3, 0, 2, 4, 4, 1, 1, 1, 2, 3, 2, 0, 4, 4, 1, 1, 1, 2, 1, 4, 4, 0, 2, 3, 3, 3, 2, 1, 4, 4, 2, 0, 3, 3, 3, 1, 2, 1, 1, 3, 3, 0, 2, 2, 1, 2, 1, 1, 3, 3, 2, 0, 2, 1, 2, 1, 1, 3, 3, 2, 2, 0],
  parents := [0, 0, 6, 6, 1, 1, 0, 0, 0, 1, 1, 6, 6, 1, 1, 0, 0, 0, 6, 0, 2, 6, 1, 1, 2, 2, 2, 6, 0, 6, 3, 1, 1, 3, 3, 3, 1, 4, 6, 6, 4, 1, 0, 0, 0, 1, 5, 6, 6, 1, 5, 0, 0, 0, 6, 0, 6, 6, 1, 1, 6, 0, 0, 7, 0, 7, 7, 1, 1, 0, 7, 0, 8, 0, 8, 8, 1, 1, 0, 0, 8],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(25, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0529_valid : lpqSparseCertificateCheck lpqK7Order9Cert0529 = true := by
  decide +kernel

theorem lpqK7Order9Cert0529_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0529 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0529_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0529.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0529 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0529 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0529 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0529 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0529 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0529 lpqK7Order9Cert0529_semantic_valid) s

theorem lpqK7Order9Cert0529_real_primal_bound (x : Fin lpqK7Order9Cert0529.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0529 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0529 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0529 lpqK7Order9Cert0529_valid x h

def lpqK7Order9Cert0530 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1306,
  edges := [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 0, 1, 1, 1, 1, 2, 2, 2, 3, 1, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 4, 2, 1, 1, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 2, 0, 2, 4, 2, 1, 1, 3, 3, 2, 2, 0],
  parents := [0, 4, 1, 1, 0, 0, 2, 2, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 4, 2, 2, 1, 1, 1, 2, 2, 2, 4, 3, 1, 3, 1, 1, 3, 3, 3, 4, 4, 1, 1, 4, 0, 2, 2, 2, 5, 5, 1, 1, 0, 5, 2, 2, 2, 4, 2, 6, 6, 1, 1, 6, 2, 2, 4, 2, 7, 7, 1, 1, 2, 7, 2, 4, 2, 8, 8, 1, 1, 2, 2, 8],
  demands := [(0, 6), (0, 7), (0, 8)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0530_valid : lpqSparseCertificateCheck lpqK7Order9Cert0530 = true := by
  decide +kernel

theorem lpqK7Order9Cert0530_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0530 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0530_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0530.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0530 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0530 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0530 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0530 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0530 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0530 lpqK7Order9Cert0530_semantic_valid) s

theorem lpqK7Order9Cert0530_real_primal_bound (x : Fin lpqK7Order9Cert0530.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0530 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0530 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0530 lpqK7Order9Cert0530_valid x h

def lpqK7Order9Cert0531 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1307,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (2, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 3, 4, 2, 2, 1, 1, 1, 5, 0, 2, 1, 3, 3, 4, 4, 4, 3, 2, 0, 1, 1, 1, 2, 2, 2, 4, 1, 1, 0, 2, 2, 3, 3, 3, 2, 3, 1, 2, 0, 2, 1, 1, 1, 2, 3, 1, 2, 2, 0, 1, 1, 1, 1, 4, 2, 3, 1, 1, 0, 2, 2, 1, 4, 2, 3, 1, 1, 2, 0, 2, 1, 4, 2, 3, 1, 1, 2, 2, 0],
  parents := [0, 3, 4, 2, 6, 6, 0, 0, 0, 6, 1, 3, 1, 2, 2, 4, 4, 4, 6, 3, 2, 2, 2, 2, 4, 4, 4, 6, 3, 3, 3, 2, 2, 4, 4, 4, 6, 3, 4, 2, 4, 2, 4, 4, 4, 6, 3, 5, 2, 2, 5, 5, 5, 5, 6, 3, 4, 2, 6, 6, 6, 0, 0, 7, 3, 4, 2, 7, 7, 0, 7, 0, 8, 3, 4, 2, 8, 8, 0, 0, 8],
  demands := [(0, 3), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0531_valid : lpqSparseCertificateCheck lpqK7Order9Cert0531 = true := by
  decide +kernel

theorem lpqK7Order9Cert0531_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0531 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0531_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0531.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0531 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0531 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0531 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0531 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0531 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0531 lpqK7Order9Cert0531_semantic_valid) s

theorem lpqK7Order9Cert0531_real_primal_bound (x : Fin lpqK7Order9Cert0531.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0531 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0531 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0531 lpqK7Order9Cert0531_valid x h

def lpqK7Order9Cert0532 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1308,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 1, 1, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 2, 2, 0, 1, 1, 3, 3, 3, 3, 3, 1, 1, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 5, 2, 1, 0, 0, 0, 6, 1, 6, 5, 3, 1, 1, 1, 1, 6, 6, 2, 4, 2, 3, 2, 2, 2, 6, 5, 4, 3, 3, 3, 2, 2, 2, 6, 6, 4, 4, 4, 3, 2, 2, 2, 6, 5, 6, 5, 3, 5, 1, 1, 1, 6, 6, 6, 5, 2, 1, 6, 0, 0, 7, 7, 7, 5, 2, 1, 0, 7, 0, 8, 8, 8, 5, 2, 1, 0, 0, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0532_valid : lpqSparseCertificateCheck lpqK7Order9Cert0532 = true := by
  decide +kernel

theorem lpqK7Order9Cert0532_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0532 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0532_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0532.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0532 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0532 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0532 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0532 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0532 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0532 lpqK7Order9Cert0532_semantic_valid) s

theorem lpqK7Order9Cert0532_real_primal_bound (x : Fin lpqK7Order9Cert0532.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0532 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0532 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0532 lpqK7Order9Cert0532_valid x h

def lpqK7Order9Cert0533 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1309,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 2, 3, 1, 1, 1, 2, 0, 2, 3, 2, 1, 1, 1, 1, 4, 2, 0, 1, 2, 1, 3, 3, 3, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 3, 1, 1, 2, 1, 0, 2, 2, 2, 1, 1, 3, 2, 1, 2, 0, 2, 2, 1, 1, 3, 2, 1, 2, 2, 0, 2, 1, 1, 3, 2, 1, 2, 2, 2, 0],
  parents := [0, 6, 5, 4, 6, 1, 0, 0, 0, 6, 1, 5, 2, 5, 1, 1, 1, 1, 6, 5, 2, 2, 3, 2, 4, 4, 4, 6, 5, 3, 3, 3, 2, 4, 4, 4, 6, 5, 3, 4, 4, 4, 4, 4, 4, 6, 5, 5, 2, 5, 5, 1, 1, 1, 6, 6, 5, 4, 6, 1, 6, 0, 0, 7, 7, 5, 4, 7, 1, 0, 7, 0, 8, 8, 5, 4, 8, 1, 0, 0, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0533_valid : lpqSparseCertificateCheck lpqK7Order9Cert0533 = true := by
  decide +kernel

theorem lpqK7Order9Cert0533_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0533 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0533_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0533.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0533 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0533 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0533 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0533 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0533 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0533 lpqK7Order9Cert0533_semantic_valid) s

theorem lpqK7Order9Cert0533_real_primal_bound (x : Fin lpqK7Order9Cert0533.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0533 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0533 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0533 lpqK7Order9Cert0533_valid x h

def lpqK7Order9Cert0534 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1310,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 4, 6, 6, 2, 2, 0, 0, 0, 6, 1, 4, 4, 1, 1, 2, 2, 2, 6, 4, 2, 4, 2, 2, 2, 2, 2, 6, 4, 4, 3, 3, 3, 3, 3, 3, 6, 4, 4, 4, 4, 1, 2, 2, 2, 6, 5, 5, 5, 1, 5, 2, 2, 2, 6, 4, 6, 6, 2, 2, 6, 0, 0, 7, 4, 7, 7, 2, 2, 0, 7, 0, 8, 4, 8, 8, 2, 2, 0, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0534_valid : lpqSparseCertificateCheck lpqK7Order9Cert0534 = true := by
  decide +kernel

theorem lpqK7Order9Cert0534_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0534 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0534_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0534.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0534 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0534 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0534 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0534 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0534 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0534 lpqK7Order9Cert0534_semantic_valid) s

theorem lpqK7Order9Cert0534_real_primal_bound (x : Fin lpqK7Order9Cert0534.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0534 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0534 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0534 lpqK7Order9Cert0534_valid x h

def lpqK7Order9Cert0535 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1314,
  edges := [(0, 4), (0, 6), (1, 3), (1, 5), (2, 4), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 1, 2, 1, 3, 3, 3, 0, 3, 1, 2, 1, 2, 2, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 2, 1, 2, 0, 3, 2, 1, 1, 1, 1, 2, 1, 3, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 1, 1, 1, 2, 1, 1, 2, 1, 0, 2, 2, 3, 2, 1, 1, 2, 1, 2, 0, 2, 3, 2, 1, 1, 2, 1, 2, 2, 0],
  parents := [0, 5, 4, 6, 0, 4, 0, 2, 2, 6, 1, 6, 1, 5, 1, 3, 3, 3, 4, 5, 2, 6, 2, 4, 2, 2, 2, 6, 3, 6, 3, 5, 1, 3, 3, 3, 4, 5, 4, 6, 4, 4, 0, 2, 2, 4, 5, 4, 1, 5, 5, 5, 5, 5, 6, 3, 6, 6, 0, 6, 6, 2, 2, 4, 3, 7, 7, 2, 7, 2, 7, 2, 4, 3, 8, 8, 2, 8, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0535_valid : lpqSparseCertificateCheck lpqK7Order9Cert0535 = true := by
  decide +kernel

theorem lpqK7Order9Cert0535_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0535 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0535_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0535.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0535 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0535 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0535 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0535 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0535 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0535 lpqK7Order9Cert0535_semantic_valid) s

theorem lpqK7Order9Cert0535_real_primal_bound (x : Fin lpqK7Order9Cert0535.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0535 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0535 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0535 lpqK7Order9Cert0535_valid x h

def lpqK7Order9Cert0536 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1315,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 2, 2, 1, 1, 1, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 3, 3, 3, 1, 2, 1, 0, 3, 3, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 1, 2, 1, 2, 3, 2, 0, 1, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 2, 1, 2, 3, 2, 1, 1, 2, 0, 2, 1, 2, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 0, 6, 6, 0, 0, 0, 3, 1, 1, 2, 1, 1, 4, 4, 4, 3, 2, 2, 2, 1, 1, 4, 4, 4, 3, 2, 3, 3, 6, 6, 0, 0, 0, 6, 4, 1, 2, 4, 1, 4, 4, 4, 6, 5, 1, 2, 1, 5, 5, 5, 5, 6, 4, 3, 0, 6, 6, 6, 0, 0, 7, 4, 3, 0, 7, 7, 0, 7, 0, 8, 4, 3, 0, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0536_valid : lpqSparseCertificateCheck lpqK7Order9Cert0536 = true := by
  decide +kernel

theorem lpqK7Order9Cert0536_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0536 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0536_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0536.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0536 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0536 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0536 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0536 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0536 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0536 lpqK7Order9Cert0536_semantic_valid) s

theorem lpqK7Order9Cert0536_real_primal_bound (x : Fin lpqK7Order9Cert0536.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0536 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0536 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0536 lpqK7Order9Cert0536_valid x h

def lpqK7Order9Cert0537 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1316,
  edges := [(0, 1), (0, 3), (1, 2), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 1, 2, 2, 3, 3, 3, 1, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 2, 1, 2, 1, 1, 0, 2, 2, 3, 2, 1, 2, 1, 1, 2, 0, 2, 3, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 0, 1, 0, 3, 3, 2, 2, 2, 1, 1, 1, 0, 3, 3, 2, 2, 2, 1, 2, 2, 2, 3, 3, 2, 2, 2, 3, 0, 3, 3, 3, 3, 2, 2, 2, 3, 0, 3, 4, 4, 3, 4, 4, 4, 3, 0, 3, 5, 3, 5, 5, 5, 5, 1, 2, 6, 2, 6, 6, 6, 2, 2, 1, 2, 7, 2, 7, 7, 2, 7, 2, 1, 2, 8, 2, 8, 8, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0537_valid : lpqSparseCertificateCheck lpqK7Order9Cert0537 = true := by
  decide +kernel

theorem lpqK7Order9Cert0537_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0537 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0537_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0537.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0537 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0537 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0537 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0537 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0537 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0537 lpqK7Order9Cert0537_semantic_valid) s

theorem lpqK7Order9Cert0537_real_primal_bound (x : Fin lpqK7Order9Cert0537.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0537 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0537 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0537 lpqK7Order9Cert0537_valid x h

def lpqK7Order9Cert0538 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1317,
  edges := [(0, 5), (0, 6), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 2, 1, 1, 3, 3, 3, 0, 3, 1, 1, 2, 2, 2, 2, 2, 3, 0, 2, 2, 1, 1, 1, 1, 2, 1, 2, 0, 2, 3, 1, 1, 1, 2, 1, 2, 2, 0, 1, 3, 1, 1, 1, 2, 1, 3, 1, 0, 2, 2, 2, 1, 2, 1, 1, 3, 2, 0, 2, 2, 3, 2, 1, 1, 1, 2, 2, 0, 2, 3, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 4, 5, 6, 5, 0, 0, 2, 2, 6, 1, 6, 1, 1, 4, 3, 3, 3, 5, 4, 2, 6, 5, 2, 2, 2, 2, 6, 3, 6, 3, 1, 4, 3, 3, 3, 5, 4, 5, 1, 4, 4, 3, 4, 4, 5, 4, 5, 6, 5, 5, 0, 2, 2, 6, 3, 6, 6, 5, 0, 6, 2, 2, 5, 3, 7, 7, 7, 2, 2, 7, 2, 5, 3, 8, 8, 8, 2, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0538_valid : lpqSparseCertificateCheck lpqK7Order9Cert0538 = true := by
  decide +kernel

theorem lpqK7Order9Cert0538_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0538 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0538_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0538.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0538 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0538 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0538 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0538 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0538 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0538 lpqK7Order9Cert0538_semantic_valid) s

theorem lpqK7Order9Cert0538_real_primal_bound (x : Fin lpqK7Order9Cert0538.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0538 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0538 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0538 lpqK7Order9Cert0538_valid x h

def lpqK7Order9Cert0539 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1318,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 5, 5, 2, 0, 0, 0, 0, 6, 1, 4, 4, 1, 2, 1, 1, 1, 5, 4, 2, 4, 2, 2, 1, 1, 1, 5, 4, 4, 3, 3, 3, 3, 3, 3, 6, 4, 4, 4, 4, 2, 1, 1, 1, 5, 6, 5, 5, 2, 5, 0, 0, 0, 6, 6, 5, 6, 1, 0, 6, 0, 0, 7, 7, 5, 7, 1, 0, 0, 7, 0, 8, 8, 5, 8, 1, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0539_valid : lpqSparseCertificateCheck lpqK7Order9Cert0539 = true := by
  decide +kernel

theorem lpqK7Order9Cert0539_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0539 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0539_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0539.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0539 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0539 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0539 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0539 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0539 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0539 lpqK7Order9Cert0539_semantic_valid) s

theorem lpqK7Order9Cert0539_real_primal_bound (x : Fin lpqK7Order9Cert0539.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0539 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0539 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0539 lpqK7Order9Cert0539_valid x h

def lpqK7Order9Cert0540 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1319,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 2, 2, 1, 1, 1, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 3, 3, 3, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 2, 1, 2, 3, 2, 1, 1, 2, 0, 2, 1, 2, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 0, 3, 3, 0, 0, 0, 3, 1, 1, 2, 1, 1, 4, 4, 4, 3, 2, 2, 2, 1, 1, 4, 4, 4, 3, 2, 3, 3, 3, 3, 0, 0, 0, 3, 4, 1, 4, 4, 1, 4, 4, 4, 3, 5, 1, 5, 1, 5, 5, 5, 5, 6, 4, 3, 0, 6, 6, 6, 0, 0, 7, 4, 3, 0, 7, 7, 0, 7, 0, 8, 4, 3, 0, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0540_valid : lpqSparseCertificateCheck lpqK7Order9Cert0540 = true := by
  decide +kernel

theorem lpqK7Order9Cert0540_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0540 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0540_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0540.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0540 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0540 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0540 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0540 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0540 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0540 lpqK7Order9Cert0540_semantic_valid) s

theorem lpqK7Order9Cert0540_real_primal_bound (x : Fin lpqK7Order9Cert0540.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0540 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0540 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0540 lpqK7Order9Cert0540_valid x h

def lpqK7Order9Cert0541 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1320,
  edges := [(0, 1), (0, 2), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 1, 1, 3, 3, 3, 2, 2, 2, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 0, 0, 6, 6, 6, 1, 1, 1, 1, 1, 0, 6, 6, 6, 1, 1, 1, 2, 0, 2, 6, 6, 6, 2, 2, 2, 1, 6, 6, 3, 6, 6, 3, 3, 3, 1, 6, 6, 6, 4, 6, 4, 4, 4, 1, 6, 6, 6, 6, 5, 5, 5, 5, 1, 6, 6, 6, 6, 6, 6, 1, 1, 1, 7, 7, 7, 7, 7, 1, 7, 1, 1, 8, 8, 8, 8, 8, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0541_valid : lpqSparseCertificateCheck lpqK7Order9Cert0541 = true := by
  decide +kernel

theorem lpqK7Order9Cert0541_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0541 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0541_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0541.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0541 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0541 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0541 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0541 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0541 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0541 lpqK7Order9Cert0541_semantic_valid) s

theorem lpqK7Order9Cert0541_real_primal_bound (x : Fin lpqK7Order9Cert0541.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0541 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0541 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0541 lpqK7Order9Cert0541_valid x h

def lpqK7Order9Cert0542 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1337,
  edges := [(0, 4), (1, 3), (1, 7), (1, 8), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 2, 2, 3, 3, 4, 0, 2, 1, 3, 2, 2, 1, 1, 2, 2, 0, 1, 1, 2, 2, 1, 1, 3, 1, 1, 0, 2, 1, 1, 2, 2, 1, 3, 1, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 3, 3, 2, 2, 2, 1, 1, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 0, 2, 3, 1, 1, 2, 2, 3, 3, 2, 0],
  parents := [0, 3, 4, 2, 0, 4, 4, 2, 2, 4, 1, 3, 1, 2, 3, 3, 1, 1, 4, 3, 2, 2, 2, 3, 3, 2, 2, 4, 3, 3, 3, 2, 3, 3, 1, 1, 4, 3, 4, 2, 4, 4, 4, 2, 2, 4, 3, 3, 5, 5, 5, 3, 1, 1, 4, 3, 3, 6, 6, 3, 6, 1, 1, 4, 7, 7, 1, 2, 3, 3, 7, 1, 4, 8, 8, 1, 2, 3, 3, 1, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0542_valid : lpqSparseCertificateCheck lpqK7Order9Cert0542 = true := by
  decide +kernel

theorem lpqK7Order9Cert0542_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0542 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0542_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0542.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0542 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0542 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0542 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0542 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0542 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0542 lpqK7Order9Cert0542_semantic_valid) s

theorem lpqK7Order9Cert0542_real_primal_bound (x : Fin lpqK7Order9Cert0542.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0542 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0542 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0542 lpqK7Order9Cert0542_valid x h

def lpqK7Order9Cert0543 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1362,
  edges := [(0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (1, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 4, 2, 2, 1, 1, 1, 3, 0, 1, 1, 1, 1, 2, 2, 2, 4, 1, 0, 2, 2, 2, 3, 3, 3, 4, 1, 2, 0, 2, 2, 3, 3, 3, 2, 1, 2, 2, 0, 2, 1, 1, 1, 2, 1, 2, 2, 2, 0, 1, 1, 1, 1, 2, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 3, 1, 1, 2, 0, 2, 1, 2, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 4, 1, 1, 6, 6, 0, 0, 0, 6, 1, 1, 1, 1, 1, 4, 4, 4, 6, 2, 2, 1, 1, 1, 4, 4, 4, 6, 3, 1, 3, 1, 1, 4, 4, 4, 6, 4, 1, 1, 4, 1, 4, 4, 4, 6, 5, 1, 1, 1, 5, 5, 5, 5, 6, 4, 1, 1, 6, 6, 6, 0, 0, 7, 4, 1, 1, 7, 7, 0, 7, 0, 8, 4, 1, 1, 8, 8, 0, 0, 8],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0543_valid : lpqSparseCertificateCheck lpqK7Order9Cert0543 = true := by
  decide +kernel

theorem lpqK7Order9Cert0543_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0543 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0543_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0543.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0543 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0543 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0543 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0543 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0543 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0543 lpqK7Order9Cert0543_semantic_valid) s

theorem lpqK7Order9Cert0543_real_primal_bound (x : Fin lpqK7Order9Cert0543.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0543 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0543 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0543 lpqK7Order9Cert0543_valid x h

def lpqK7Order9Cert0544 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1363,
  edges := [(0, 1), (0, 2), (0, 6), (0, 7), (0, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 0, 2, 3, 3, 3, 2, 2, 2, 1, 2, 0, 3, 3, 3, 2, 2, 2, 2, 3, 3, 0, 2, 2, 1, 1, 1, 2, 3, 3, 2, 0, 2, 1, 1, 1, 2, 3, 3, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 1, 2, 2, 1, 1, 1, 2, 0, 2, 1, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 0, 0, 6, 6, 6, 0, 0, 0, 1, 1, 0, 6, 6, 6, 0, 0, 0, 2, 0, 2, 6, 6, 6, 0, 0, 0, 6, 0, 0, 3, 6, 6, 3, 3, 3, 6, 0, 0, 6, 4, 6, 4, 4, 4, 6, 0, 0, 6, 6, 5, 5, 5, 5, 6, 0, 0, 6, 6, 6, 6, 0, 0, 7, 0, 0, 7, 7, 7, 0, 7, 0, 8, 0, 0, 8, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0544_valid : lpqSparseCertificateCheck lpqK7Order9Cert0544 = true := by
  decide +kernel

theorem lpqK7Order9Cert0544_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0544 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0544_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0544.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0544 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0544 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0544 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0544 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0544 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0544 lpqK7Order9Cert0544_semantic_valid) s

theorem lpqK7Order9Cert0544_real_primal_bound (x : Fin lpqK7Order9Cert0544.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0544 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0544 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0544 lpqK7Order9Cert0544_valid x h

def lpqK7Order9Cert0545 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1365,
  edges := [(0, 3), (1, 2), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 1, 3, 3, 3, 2, 2, 2, 3, 1, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 2, 6, 0, 6, 6, 3, 3, 3, 3, 1, 1, 6, 6, 6, 2, 2, 2, 3, 2, 2, 6, 6, 6, 2, 2, 2, 3, 2, 6, 3, 6, 6, 3, 3, 3, 3, 2, 6, 6, 4, 6, 4, 4, 4, 3, 2, 6, 6, 6, 5, 5, 5, 5, 3, 2, 6, 6, 6, 6, 6, 2, 2, 3, 2, 7, 7, 7, 7, 2, 7, 2, 3, 2, 8, 8, 8, 8, 2, 2, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0545_valid : lpqSparseCertificateCheck lpqK7Order9Cert0545 = true := by
  decide +kernel

theorem lpqK7Order9Cert0545_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0545 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0545_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0545.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0545 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0545 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0545 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0545 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0545 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0545 lpqK7Order9Cert0545_semantic_valid) s

theorem lpqK7Order9Cert0545_real_primal_bound (x : Fin lpqK7Order9Cert0545.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0545 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0545 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0545 lpqK7Order9Cert0545_valid x h

def lpqK7Order9Cert0546 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1366,
  edges := [(0, 3), (1, 2), (1, 6), (1, 7), (1, 8), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 3, 3, 2, 2, 2, 3, 0, 1, 2, 2, 2, 1, 1, 1, 2, 1, 0, 1, 3, 3, 2, 2, 2, 1, 2, 1, 0, 2, 2, 1, 1, 1, 3, 2, 3, 2, 0, 2, 1, 1, 1, 3, 2, 3, 2, 2, 0, 1, 1, 1, 2, 1, 2, 1, 1, 1, 0, 2, 2, 2, 1, 2, 1, 1, 1, 2, 0, 2, 2, 1, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 0, 6, 6, 3, 3, 3, 3, 1, 1, 2, 6, 6, 1, 1, 1, 3, 2, 2, 2, 6, 6, 1, 1, 1, 3, 2, 3, 3, 6, 6, 3, 3, 3, 3, 6, 1, 6, 4, 6, 4, 4, 4, 3, 6, 1, 6, 6, 5, 5, 5, 5, 3, 6, 1, 6, 6, 6, 6, 1, 1, 3, 7, 1, 7, 7, 7, 1, 7, 1, 3, 8, 1, 8, 8, 8, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0546_valid : lpqSparseCertificateCheck lpqK7Order9Cert0546 = true := by
  decide +kernel

theorem lpqK7Order9Cert0546_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0546 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0546_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0546.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0546 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0546 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0546 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0546 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0546 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0546 lpqK7Order9Cert0546_semantic_valid) s

theorem lpqK7Order9Cert0546_real_primal_bound (x : Fin lpqK7Order9Cert0546.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0546 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0546 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0546 lpqK7Order9Cert0546_valid x h

def lpqK7Order9Cert0547 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1368,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 2, 1, 1, 1, 1, 3, 0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 1, 2, 1, 2, 0, 2, 3, 3, 1, 1, 2, 1, 2, 2, 0, 3, 3, 1, 1, 1, 2, 1, 3, 3, 0, 2, 2, 2, 1, 2, 1, 3, 3, 2, 0, 2, 2, 1, 2, 1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 2, 5, 7, 7, 0, 0, 0, 0, 5, 1, 1, 1, 1, 2, 2, 2, 2, 5, 2, 2, 1, 1, 2, 2, 2, 2, 7, 3, 1, 3, 1, 2, 2, 3, 3, 7, 4, 1, 1, 4, 2, 2, 4, 4, 5, 2, 5, 7, 7, 5, 0, 0, 0, 6, 2, 6, 7, 7, 0, 6, 0, 0, 7, 2, 7, 7, 7, 0, 0, 7, 0, 8, 2, 8, 8, 8, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0547_valid : lpqSparseCertificateCheck lpqK7Order9Cert0547 = true := by
  decide +kernel

theorem lpqK7Order9Cert0547_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0547 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0547_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0547.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0547 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0547 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0547 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0547 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0547 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0547 lpqK7Order9Cert0547_semantic_valid) s

theorem lpqK7Order9Cert0547_real_primal_bound (x : Fin lpqK7Order9Cert0547.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0547 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0547 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0547 lpqK7Order9Cert0547_valid x h

def lpqK7Order9Cert0548 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1370,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 1, 1, 2, 0, 3, 3, 2, 2, 1, 1, 1, 3, 3, 0, 2, 1, 1, 2, 2, 2, 3, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2, 1, 1, 2, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2, 1, 1, 2, 2, 1, 1, 2, 0, 2, 1, 1, 2, 2, 1, 1, 2, 2, 0],
  parents := [0, 6, 4, 4, 6, 6, 0, 0, 0, 6, 1, 4, 4, 6, 6, 1, 1, 1, 6, 6, 2, 4, 2, 2, 4, 4, 4, 6, 6, 4, 3, 3, 3, 4, 4, 4, 6, 6, 4, 4, 4, 2, 4, 4, 4, 6, 6, 5, 5, 2, 5, 5, 5, 5, 6, 6, 4, 4, 6, 6, 6, 0, 0, 7, 7, 4, 4, 7, 7, 0, 7, 0, 8, 8, 4, 4, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0548_valid : lpqSparseCertificateCheck lpqK7Order9Cert0548 = true := by
  decide +kernel

theorem lpqK7Order9Cert0548_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0548 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0548_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0548.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0548 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0548 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0548 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0548 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0548 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0548 lpqK7Order9Cert0548_semantic_valid) s

theorem lpqK7Order9Cert0548_real_primal_bound (x : Fin lpqK7Order9Cert0548.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0548 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0548 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0548 lpqK7Order9Cert0548_valid x h

def lpqK7Order9Cert0549 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1372,
  edges := [(0, 4), (1, 3), (2, 4), (2, 5), (2, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 3, 3, 2, 2, 4, 0, 4, 1, 3, 3, 3, 2, 2, 2, 4, 0, 3, 1, 1, 1, 2, 2, 3, 1, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0],
  parents := [0, 3, 4, 7, 0, 2, 2, 4, 4, 4, 1, 4, 1, 7, 7, 7, 3, 3, 4, 3, 2, 7, 2, 2, 2, 4, 4, 4, 3, 4, 3, 7, 7, 7, 3, 3, 4, 3, 4, 7, 4, 2, 2, 4, 4, 4, 3, 5, 7, 2, 5, 2, 5, 5, 4, 3, 6, 7, 2, 2, 6, 6, 6, 4, 3, 4, 7, 7, 7, 7, 7, 3, 4, 3, 4, 8, 8, 8, 8, 3, 8],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0549_valid : lpqSparseCertificateCheck lpqK7Order9Cert0549 = true := by
  decide +kernel

theorem lpqK7Order9Cert0549_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0549 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0549_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0549.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0549 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0549 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0549 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0549 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0549 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0549 lpqK7Order9Cert0549_semantic_valid) s

theorem lpqK7Order9Cert0549_real_primal_bound (x : Fin lpqK7Order9Cert0549.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0549 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0549 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0549 lpqK7Order9Cert0549_valid x h

def lpqK7Order9Cert0550 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1373,
  edges := [(0, 5), (0, 6), (1, 4), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 3, 4, 3, 1, 1, 2, 2, 4, 0, 3, 2, 1, 3, 3, 2, 2, 3, 3, 0, 1, 2, 2, 2, 1, 1, 4, 2, 1, 0, 1, 3, 3, 2, 2, 3, 1, 2, 1, 0, 2, 2, 1, 1, 1, 3, 2, 3, 2, 0, 2, 1, 1, 1, 3, 2, 3, 2, 2, 0, 1, 1, 2, 2, 1, 2, 1, 1, 1, 0, 2, 2, 2, 1, 2, 1, 1, 1, 2, 0],
  parents := [0, 4, 7, 2, 7, 0, 0, 5, 5, 5, 1, 3, 4, 1, 7, 7, 4, 4, 5, 4, 2, 2, 3, 7, 7, 2, 2, 5, 4, 3, 3, 3, 7, 7, 2, 2, 5, 4, 3, 4, 4, 7, 7, 4, 4, 5, 4, 7, 2, 7, 5, 0, 5, 5, 6, 4, 7, 2, 7, 0, 6, 6, 6, 5, 4, 7, 2, 7, 7, 7, 7, 2, 5, 4, 8, 2, 8, 8, 8, 2, 8],
  demands := [(0, 1), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0550_valid : lpqSparseCertificateCheck lpqK7Order9Cert0550 = true := by
  decide +kernel

theorem lpqK7Order9Cert0550_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0550 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0550_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0550.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0550 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0550 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0550 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0550 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0550 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0550 lpqK7Order9Cert0550_semantic_valid) s

theorem lpqK7Order9Cert0550_real_primal_bound (x : Fin lpqK7Order9Cert0550.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0550 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0550 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0550 lpqK7Order9Cert0550_valid x h

def lpqK7Order9Cert0551 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1374,
  edges := [(0, 4), (1, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 3, 3, 2, 2, 2, 0, 3, 2, 1, 1, 1, 2, 2, 3, 3, 0, 1, 2, 2, 2, 1, 1, 2, 2, 1, 0, 1, 3, 3, 2, 2, 1, 1, 2, 1, 0, 2, 2, 1, 1, 3, 1, 2, 3, 2, 0, 2, 1, 1, 3, 1, 2, 3, 2, 2, 0, 1, 1, 2, 2, 1, 2, 1, 1, 1, 0, 2, 2, 2, 1, 2, 1, 1, 1, 2, 0],
  parents := [0, 4, 3, 4, 0, 1, 1, 4, 4, 4, 1, 3, 4, 1, 1, 1, 4, 4, 4, 4, 2, 2, 3, 7, 7, 2, 2, 4, 4, 3, 3, 3, 7, 7, 2, 2, 4, 4, 3, 4, 4, 1, 1, 4, 4, 4, 5, 7, 4, 1, 5, 1, 5, 5, 4, 6, 7, 4, 1, 1, 6, 6, 6, 4, 4, 7, 2, 7, 7, 7, 7, 2, 4, 4, 8, 2, 8, 8, 8, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0551_valid : lpqSparseCertificateCheck lpqK7Order9Cert0551 = true := by
  decide +kernel

theorem lpqK7Order9Cert0551_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0551 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0551_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0551.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0551 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0551 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0551 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0551 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0551 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0551 lpqK7Order9Cert0551_semantic_valid) s

theorem lpqK7Order9Cert0551_real_primal_bound (x : Fin lpqK7Order9Cert0551.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0551 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0551 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0551 lpqK7Order9Cert0551_valid x h

def lpqK7Order9Cert0552 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1376,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 2, 1, 1, 4, 0, 3, 2, 1, 2, 2, 3, 3, 3, 3, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 3, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 2, 1, 2, 1, 1, 0, 2, 1, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 4, 3, 7, 3, 7, 7, 0, 0, 7, 1, 3, 4, 1, 4, 4, 3, 3, 7, 4, 2, 2, 3, 4, 4, 3, 3, 7, 4, 3, 3, 3, 4, 4, 3, 3, 7, 4, 3, 4, 4, 4, 4, 3, 3, 7, 4, 3, 4, 5, 5, 4, 5, 5, 7, 4, 3, 4, 6, 4, 6, 6, 6, 7, 4, 3, 7, 3, 7, 7, 7, 0, 8, 4, 3, 8, 3, 8, 8, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0552_valid : lpqSparseCertificateCheck lpqK7Order9Cert0552 = true := by
  decide +kernel

theorem lpqK7Order9Cert0552_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0552 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0552_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0552.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0552 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0552 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0552 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0552 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0552 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0552 lpqK7Order9Cert0552_semantic_valid) s

theorem lpqK7Order9Cert0552_real_primal_bound (x : Fin lpqK7Order9Cert0552.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0552 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0552 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0552 lpqK7Order9Cert0552_valid x h

def lpqK7Order9Cert0553 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1379,
  edges := [(0, 8), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 4, 2, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 6, 2, 1, 1, 0, 8, 1, 7, 6, 6, 3, 1, 1, 1, 8, 7, 2, 5, 5, 2, 3, 2, 2, 8, 6, 5, 3, 5, 3, 3, 2, 3, 8, 6, 5, 5, 4, 4, 4, 4, 2, 8, 7, 5, 5, 5, 5, 3, 2, 2, 8, 6, 7, 6, 6, 3, 6, 1, 1, 8, 7, 7, 6, 7, 2, 1, 7, 1, 8, 8, 8, 8, 6, 2, 1, 1, 8],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0553_valid : lpqSparseCertificateCheck lpqK7Order9Cert0553 = true := by
  decide +kernel

theorem lpqK7Order9Cert0553_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0553 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0553_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0553.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0553 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0553 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0553 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0553 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0553 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0553 lpqK7Order9Cert0553_semantic_valid) s

theorem lpqK7Order9Cert0553_real_primal_bound (x : Fin lpqK7Order9Cert0553.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0553 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0553 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0553 lpqK7Order9Cert0553_valid x h

def lpqK7Order9Cert0554 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1380,
  edges := [(0, 8), (1, 5), (1, 6), (1, 8), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 2, 1, 2, 0, 2, 2, 3, 1, 1, 2, 1, 2, 2, 0, 2, 1, 3, 1, 2, 1, 2, 2, 2, 0, 1, 1, 3, 2, 1, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 1, 3, 1, 2, 0, 2, 1, 2, 3, 1, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 8, 8, 8, 2, 1, 1, 8, 0, 8, 1, 6, 5, 3, 1, 1, 5, 1, 8, 6, 2, 4, 2, 3, 2, 4, 2, 8, 5, 4, 3, 3, 3, 2, 4, 3, 8, 6, 4, 4, 4, 3, 2, 4, 2, 8, 5, 6, 5, 3, 5, 1, 5, 1, 8, 6, 6, 5, 2, 1, 6, 6, 1, 8, 5, 4, 4, 7, 7, 7, 7, 7, 8, 8, 8, 8, 2, 1, 1, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0554_valid : lpqSparseCertificateCheck lpqK7Order9Cert0554 = true := by
  decide +kernel

theorem lpqK7Order9Cert0554_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0554 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0554_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0554.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0554 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0554 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0554 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0554 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0554 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0554 lpqK7Order9Cert0554_semantic_valid) s

theorem lpqK7Order9Cert0554_real_primal_bound (x : Fin lpqK7Order9Cert0554.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0554 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0554 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0554 lpqK7Order9Cert0554_valid x h

def lpqK7Order9Cert0555 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1381,
  edges := [(0, 8), (1, 6), (1, 7), (2, 5), (2, 7), (3, 5), (3, 6), (4, 5), (4, 6), (4, 7), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 3, 2, 2, 2, 1, 3, 0, 2, 2, 2, 3, 1, 1, 2, 3, 2, 0, 2, 2, 1, 3, 1, 2, 3, 2, 2, 0, 2, 1, 1, 3, 2, 3, 2, 2, 2, 0, 1, 1, 1, 2, 2, 3, 1, 1, 1, 0, 2, 2, 1, 2, 1, 3, 1, 1, 2, 0, 2, 1, 2, 1, 1, 3, 1, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 1, 1, 0],
  parents := [0, 6, 5, 5, 5, 8, 8, 8, 0, 8, 1, 7, 6, 6, 3, 1, 1, 6, 8, 7, 2, 5, 5, 2, 3, 2, 5, 8, 6, 5, 3, 5, 3, 3, 2, 5, 8, 6, 5, 5, 4, 4, 4, 4, 5, 8, 7, 5, 5, 5, 5, 3, 2, 5, 8, 6, 7, 6, 6, 3, 6, 1, 6, 8, 7, 7, 6, 7, 2, 1, 7, 7, 8, 6, 5, 5, 5, 8, 8, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0555_valid : lpqSparseCertificateCheck lpqK7Order9Cert0555 = true := by
  decide +kernel

theorem lpqK7Order9Cert0555_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0555 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0555_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0555.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0555 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0555 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0555 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0555 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0555 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0555 lpqK7Order9Cert0555_semantic_valid) s

theorem lpqK7Order9Cert0555_real_primal_bound (x : Fin lpqK7Order9Cert0555.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0555 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0555 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0555 lpqK7Order9Cert0555_valid x h

def lpqK7Order9Cert0556 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1383,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 3, 2, 1, 1, 3, 2, 2, 0, 1, 1, 2, 1, 1, 2, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 1, 1, 1, 2, 2, 1, 0, 2, 2, 1, 1, 1, 2, 2, 1, 2, 0],
  parents := [0, 5, 4, 4, 6, 6, 0, 6, 6, 6, 1, 7, 5, 3, 1, 5, 1, 1, 6, 7, 2, 4, 2, 3, 4, 2, 2, 6, 5, 4, 3, 3, 3, 4, 3, 3, 6, 7, 4, 4, 4, 3, 4, 2, 2, 6, 5, 7, 5, 3, 5, 5, 1, 1, 6, 5, 4, 4, 6, 6, 6, 6, 6, 6, 7, 7, 7, 2, 1, 7, 7, 1, 6, 8, 8, 8, 2, 1, 8, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0556_valid : lpqSparseCertificateCheck lpqK7Order9Cert0556 = true := by
  decide +kernel

theorem lpqK7Order9Cert0556_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0556 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0556_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0556.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0556 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0556 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0556 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0556 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0556 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0556 lpqK7Order9Cert0556_semantic_valid) s

theorem lpqK7Order9Cert0556_real_primal_bound (x : Fin lpqK7Order9Cert0556.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0556 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0556 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0556 lpqK7Order9Cert0556_valid x h

def lpqK7Order9Cert0557 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1384,
  edges := [(0, 5), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 0, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 4, 1, 3, 2, 2, 3, 0, 2, 3, 1, 2, 2, 1, 1, 3, 2, 0, 1, 3, 2, 2, 1, 1, 4, 3, 1, 0, 2, 3, 1, 2, 2, 4, 1, 3, 2, 0, 3, 1, 2, 2, 1, 2, 2, 3, 3, 0, 2, 1, 1, 3, 2, 2, 1, 1, 2, 0, 1, 1, 2, 1, 1, 2, 2, 1, 1, 0, 2, 2, 1, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 7, 7, 2, 1, 0, 7, 5, 5, 5, 1, 7, 6, 1, 7, 4, 1, 1, 5, 7, 2, 2, 6, 7, 3, 2, 2, 5, 7, 3, 3, 6, 7, 3, 2, 2, 5, 4, 7, 6, 4, 7, 4, 1, 1, 5, 7, 7, 2, 1, 5, 7, 5, 5, 5, 4, 3, 6, 6, 7, 6, 6, 6, 5, 7, 7, 2, 1, 7, 7, 7, 1, 5, 8, 8, 2, 1, 8, 8, 1, 8],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0557_valid : lpqSparseCertificateCheck lpqK7Order9Cert0557 = true := by
  decide +kernel

theorem lpqK7Order9Cert0557_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0557 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0557_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0557.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0557 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0557 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0557 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0557 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0557 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0557 lpqK7Order9Cert0557_semantic_valid) s

theorem lpqK7Order9Cert0557_real_primal_bound (x : Fin lpqK7Order9Cert0557.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0557 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0557 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0557 lpqK7Order9Cert0557_valid x h

def lpqK7Order9Cert0558 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1385,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 2, 1, 1, 2, 0, 2, 3, 1, 3, 2, 1, 1, 2, 2, 0, 1, 3, 3, 2, 1, 1, 3, 3, 1, 0, 2, 2, 1, 2, 2, 3, 1, 3, 2, 0, 2, 1, 2, 2, 1, 3, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 1, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 0],
  parents := [0, 7, 7, 6, 6, 0, 5, 0, 0, 7, 1, 7, 6, 1, 6, 4, 1, 1, 7, 7, 2, 2, 6, 6, 3, 2, 2, 7, 7, 3, 3, 6, 6, 3, 2, 2, 7, 4, 7, 6, 4, 6, 4, 1, 1, 5, 7, 7, 6, 6, 5, 5, 0, 0, 5, 4, 3, 6, 6, 6, 6, 6, 6, 7, 7, 7, 2, 1, 0, 7, 7, 0, 8, 8, 8, 2, 1, 0, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0558_valid : lpqSparseCertificateCheck lpqK7Order9Cert0558 = true := by
  decide +kernel

theorem lpqK7Order9Cert0558_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0558 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0558_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0558.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0558 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0558 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0558 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0558 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0558 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0558 lpqK7Order9Cert0558_semantic_valid) s

theorem lpqK7Order9Cert0558_real_primal_bound (x : Fin lpqK7Order9Cert0558.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0558 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0558 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0558 lpqK7Order9Cert0558_valid x h

def lpqK7Order9Cert0559 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1386,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 4), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 0, 1, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 4, 3, 2, 1, 2, 2, 3, 0, 2, 3, 2, 1, 2, 1, 1, 3, 2, 0, 1, 2, 3, 2, 1, 1, 4, 3, 1, 0, 1, 2, 3, 2, 2, 3, 2, 2, 1, 0, 1, 2, 1, 1, 2, 1, 3, 2, 1, 0, 1, 2, 2, 1, 2, 2, 3, 2, 1, 0, 1, 1, 2, 1, 1, 2, 1, 2, 1, 0, 2, 2, 1, 1, 2, 1, 2, 1, 2, 0],
  parents := [0, 5, 7, 4, 5, 6, 0, 6, 6, 6, 1, 7, 4, 5, 1, 5, 1, 1, 6, 7, 2, 2, 3, 4, 7, 2, 2, 6, 7, 3, 3, 3, 4, 7, 2, 2, 6, 5, 3, 4, 4, 4, 5, 4, 4, 6, 5, 7, 4, 5, 5, 5, 1, 1, 6, 5, 7, 4, 5, 6, 6, 6, 6, 6, 7, 7, 2, 7, 1, 7, 7, 1, 6, 8, 8, 2, 8, 1, 8, 1, 8],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0559_valid : lpqSparseCertificateCheck lpqK7Order9Cert0559 = true := by
  decide +kernel

theorem lpqK7Order9Cert0559_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0559 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0559_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0559.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0559 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0559 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0559 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0559 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0559 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0559 lpqK7Order9Cert0559_semantic_valid) s

theorem lpqK7Order9Cert0559_real_primal_bound (x : Fin lpqK7Order9Cert0559.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0559 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0559 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0559 lpqK7Order9Cert0559_valid x h

def lpqK7Order9Cert0560 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1387,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 2, 1, 1, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 3, 2, 1, 1, 3, 2, 1, 0, 3, 2, 1, 2, 2, 2, 1, 2, 3, 0, 1, 2, 1, 1, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 1, 2, 1, 2, 1, 2, 1, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 0],
  parents := [0, 4, 7, 6, 5, 0, 5, 0, 0, 5, 1, 7, 6, 1, 4, 1, 4, 4, 7, 6, 2, 2, 7, 6, 3, 2, 2, 7, 6, 3, 3, 7, 6, 3, 2, 2, 5, 4, 7, 6, 4, 4, 1, 4, 4, 5, 4, 7, 6, 5, 5, 5, 0, 0, 5, 6, 3, 6, 1, 6, 6, 6, 6, 7, 4, 7, 2, 7, 0, 7, 7, 0, 8, 4, 8, 2, 8, 0, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0560_valid : lpqSparseCertificateCheck lpqK7Order9Cert0560 = true := by
  decide +kernel

theorem lpqK7Order9Cert0560_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0560 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0560_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0560.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0560 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0560 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0560 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0560 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0560 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0560 lpqK7Order9Cert0560_semantic_valid) s

theorem lpqK7Order9Cert0560_real_primal_bound (x : Fin lpqK7Order9Cert0560.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0560 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0560 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0560 lpqK7Order9Cert0560_valid x h

def lpqK7Order9Cert0561 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1388,
  edges := [(0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 2, 1, 0, 0, 7, 1, 7, 6, 6, 3, 1, 1, 1, 7, 7, 2, 5, 5, 2, 3, 2, 2, 8, 6, 5, 3, 5, 3, 3, 2, 3, 7, 6, 5, 5, 4, 4, 4, 4, 2, 7, 7, 5, 5, 5, 5, 3, 2, 2, 7, 6, 7, 6, 6, 3, 6, 1, 1, 7, 7, 7, 8, 7, 2, 1, 7, 0, 8, 8, 8, 8, 7, 2, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0561_valid : lpqSparseCertificateCheck lpqK7Order9Cert0561 = true := by
  decide +kernel

theorem lpqK7Order9Cert0561_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0561 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0561_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0561.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0561 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0561 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0561 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0561 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0561 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0561 lpqK7Order9Cert0561_semantic_valid) s

theorem lpqK7Order9Cert0561_real_primal_bound (x : Fin lpqK7Order9Cert0561.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0561 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0561 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0561 lpqK7Order9Cert0561_valid x h

def lpqK7Order9Cert0562 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1389,
  edges := [(0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 2, 1, 1, 2, 0, 2, 2, 3, 1, 2, 1, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 0, 1, 1, 2, 3, 1, 3, 3, 1, 1, 0, 2, 1, 2, 2, 3, 1, 3, 1, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 1, 3, 2, 2, 1, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0],
  parents := [0, 7, 7, 8, 2, 1, 7, 0, 0, 7, 1, 7, 5, 3, 1, 5, 1, 1, 7, 7, 2, 4, 2, 3, 4, 2, 2, 8, 5, 4, 3, 3, 3, 4, 2, 3, 7, 7, 4, 4, 4, 3, 4, 2, 2, 7, 5, 7, 5, 3, 5, 5, 1, 1, 7, 5, 4, 4, 6, 6, 6, 6, 6, 7, 7, 7, 8, 2, 1, 7, 7, 0, 8, 8, 8, 8, 2, 1, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0562_valid : lpqSparseCertificateCheck lpqK7Order9Cert0562 = true := by
  decide +kernel

theorem lpqK7Order9Cert0562_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0562 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0562_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0562.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0562 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0562 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0562 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0562 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0562 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0562 lpqK7Order9Cert0562_semantic_valid) s

theorem lpqK7Order9Cert0562_real_primal_bound (x : Fin lpqK7Order9Cert0562.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0562 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0562 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0562 lpqK7Order9Cert0562_valid x h

def lpqK7Order9Cert0563 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1390,
  edges := [(0, 7), (0, 8), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 2, 1, 1, 2, 0, 2, 3, 1, 2, 2, 1, 1, 2, 2, 0, 1, 3, 2, 2, 1, 1, 3, 3, 1, 0, 2, 1, 1, 2, 2, 3, 1, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 1, 1, 2, 2, 2, 1, 1, 2, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 0, 2, 1, 1, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 7, 7, 2, 1, 7, 7, 0, 0, 7, 1, 7, 5, 1, 4, 4, 1, 1, 7, 7, 2, 2, 5, 3, 3, 2, 2, 7, 7, 3, 3, 5, 3, 3, 2, 2, 7, 4, 7, 5, 4, 4, 4, 1, 1, 7, 4, 3, 5, 5, 5, 3, 5, 5, 7, 4, 3, 6, 6, 3, 6, 6, 6, 7, 7, 7, 2, 1, 7, 7, 7, 0, 8, 8, 8, 2, 1, 8, 8, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0563_valid : lpqSparseCertificateCheck lpqK7Order9Cert0563 = true := by
  decide +kernel

theorem lpqK7Order9Cert0563_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0563 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0563_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0563.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0563 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0563 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0563 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0563 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0563 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0563 lpqK7Order9Cert0563_semantic_valid) s

theorem lpqK7Order9Cert0563_real_primal_bound (x : Fin lpqK7Order9Cert0563.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0563 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0563 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0563 lpqK7Order9Cert0563_valid x h

def lpqK7Order9Cert0564 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1392,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 1, 1, 3, 0, 4, 3, 1, 1, 2, 2, 2, 3, 4, 0, 1, 3, 3, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 1, 2, 1, 3, 2, 0, 2, 1, 1, 1, 2, 1, 3, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 1, 2, 2, 1, 1, 1, 2, 0, 2, 1, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 4, 3, 6, 6, 6, 0, 0, 0, 6, 1, 3, 6, 1, 1, 4, 4, 4, 6, 4, 2, 2, 6, 6, 3, 3, 3, 6, 4, 3, 3, 6, 6, 3, 3, 3, 6, 4, 3, 6, 4, 1, 4, 4, 4, 6, 5, 3, 6, 1, 5, 5, 5, 5, 6, 4, 3, 6, 6, 6, 6, 0, 0, 7, 4, 3, 7, 7, 7, 0, 7, 0, 8, 4, 3, 8, 8, 8, 0, 0, 8],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0564_valid : lpqSparseCertificateCheck lpqK7Order9Cert0564 = true := by
  decide +kernel

theorem lpqK7Order9Cert0564_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0564 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0564_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0564.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0564 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0564 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0564 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0564 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0564 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0564 lpqK7Order9Cert0564_semantic_valid) s

theorem lpqK7Order9Cert0564_real_primal_bound (x : Fin lpqK7Order9Cert0564.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0564 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0564 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0564 lpqK7Order9Cert0564_valid x h

def lpqK7Order9Cert0565 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1393,
  edges := [(0, 6), (0, 7), (0, 8), (1, 3), (2, 3), (2, 4), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 1, 1, 3, 0, 2, 1, 3, 3, 2, 2, 2, 3, 2, 0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1, 2, 3, 1, 2, 0, 2, 1, 1, 1, 2, 3, 1, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 1, 2, 2, 1, 1, 1, 2, 0, 2, 1, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 3, 3, 6, 6, 6, 0, 0, 0, 6, 1, 3, 1, 2, 2, 3, 3, 3, 6, 3, 2, 2, 2, 2, 3, 3, 3, 6, 3, 3, 3, 2, 2, 3, 3, 3, 6, 3, 4, 2, 4, 2, 4, 4, 4, 6, 3, 5, 2, 2, 5, 5, 5, 5, 6, 3, 3, 6, 6, 6, 6, 0, 0, 7, 3, 3, 7, 7, 7, 0, 7, 0, 8, 3, 3, 8, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0565_valid : lpqSparseCertificateCheck lpqK7Order9Cert0565 = true := by
  decide +kernel

theorem lpqK7Order9Cert0565_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0565 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0565_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0565.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0565 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0565 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0565 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0565 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0565 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0565 lpqK7Order9Cert0565_semantic_valid) s

theorem lpqK7Order9Cert0565_real_primal_bound (x : Fin lpqK7Order9Cert0565.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0565 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0565 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0565 lpqK7Order9Cert0565_valid x h

def lpqK7Order9Cert0566 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1394,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 1, 2, 0, 2, 3, 1, 2, 1, 1, 1, 2, 2, 0, 1, 3, 2, 1, 1, 1, 3, 3, 1, 0, 2, 1, 2, 2, 2, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 0, 2, 2, 1, 1, 1, 2, 2, 1, 2, 0, 2, 1, 1, 1, 2, 2, 1, 2, 2, 0],
  parents := [0, 6, 6, 2, 1, 6, 0, 0, 0, 6, 1, 6, 5, 1, 4, 1, 1, 1, 6, 6, 2, 2, 5, 3, 2, 2, 2, 6, 6, 3, 3, 5, 3, 2, 2, 2, 6, 4, 6, 5, 4, 4, 1, 1, 1, 6, 4, 3, 5, 5, 5, 5, 5, 5, 6, 6, 6, 2, 1, 6, 6, 0, 0, 7, 7, 7, 2, 1, 7, 0, 7, 0, 8, 8, 8, 2, 1, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0566_valid : lpqSparseCertificateCheck lpqK7Order9Cert0566 = true := by
  decide +kernel

theorem lpqK7Order9Cert0566_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0566 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0566_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0566.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0566 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0566 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0566 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0566 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0566 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0566 lpqK7Order9Cert0566_semantic_valid) s

theorem lpqK7Order9Cert0566_real_primal_bound (x : Fin lpqK7Order9Cert0566.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0566 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0566 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0566 lpqK7Order9Cert0566_valid x h

def lpqK7Order9Cert0567 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1395,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 1, 1, 3, 0, 3, 2, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 1, 2, 1, 2, 1, 1, 2, 0, 2, 1, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 4, 6, 2, 6, 6, 0, 0, 0, 6, 1, 3, 4, 1, 1, 4, 4, 4, 6, 4, 2, 2, 3, 3, 2, 2, 2, 6, 4, 3, 3, 3, 3, 2, 2, 2, 6, 4, 3, 4, 4, 1, 4, 4, 4, 6, 5, 3, 5, 1, 5, 5, 5, 5, 6, 4, 6, 2, 6, 6, 6, 0, 0, 7, 4, 7, 2, 7, 7, 0, 7, 0, 8, 4, 8, 2, 8, 8, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0567_valid : lpqSparseCertificateCheck lpqK7Order9Cert0567 = true := by
  decide +kernel

theorem lpqK7Order9Cert0567_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0567 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0567_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0567.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0567 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0567 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0567 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0567 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0567 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0567 lpqK7Order9Cert0567_semantic_valid) s

theorem lpqK7Order9Cert0567_real_primal_bound (x : Fin lpqK7Order9Cert0567.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0567 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0567 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0567 lpqK7Order9Cert0567_valid x h

def lpqK7Order9Cert0568 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1396,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 2, 1, 1, 1, 1, 2, 0, 1, 2, 2, 3, 3, 1, 1, 3, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 1, 3, 3, 2, 2, 1, 2, 0, 1, 1, 3, 3, 1, 3, 2, 1, 1, 0, 2, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 2, 1, 1, 2, 3, 3, 2, 2, 0, 2, 1, 1, 2, 3, 3, 2, 2, 2, 0],
  parents := [0, 7, 3, 5, 5, 0, 0, 0, 0, 7, 1, 1, 2, 2, 3, 3, 1, 1, 7, 2, 2, 2, 2, 3, 3, 1, 1, 5, 2, 3, 3, 2, 3, 3, 1, 1, 5, 2, 4, 2, 4, 4, 4, 1, 1, 5, 7, 3, 5, 5, 5, 0, 0, 0, 6, 7, 3, 6, 6, 0, 6, 0, 0, 7, 7, 1, 5, 5, 0, 0, 7, 0, 8, 8, 1, 5, 5, 0, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0568_valid : lpqSparseCertificateCheck lpqK7Order9Cert0568 = true := by
  decide +kernel

theorem lpqK7Order9Cert0568_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0568 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0568_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0568.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0568 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0568 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0568 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0568 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0568 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0568 lpqK7Order9Cert0568_semantic_valid) s

theorem lpqK7Order9Cert0568_real_primal_bound (x : Fin lpqK7Order9Cert0568.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0568 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0568 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0568 lpqK7Order9Cert0568_valid x h

def lpqK7Order9Cert0569 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1397,
  edges := [(0, 2), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 2, 2, 3, 3, 1, 1, 2, 0, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 1, 3, 3, 2, 2, 1, 2, 0, 1, 1, 3, 3, 3, 1, 2, 1, 1, 0, 2, 2, 2, 3, 1, 2, 1, 1, 2, 0, 2, 2, 1, 1, 2, 3, 3, 2, 2, 0, 2, 1, 1, 2, 3, 3, 2, 2, 2, 0],
  parents := [0, 2, 0, 2, 2, 1, 1, 0, 0, 2, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 0, 2, 2, 3, 3, 2, 3, 3, 0, 0, 2, 2, 4, 2, 4, 4, 4, 0, 0, 2, 5, 1, 5, 5, 5, 1, 1, 1, 2, 6, 1, 6, 6, 1, 6, 1, 1, 7, 7, 0, 2, 2, 1, 1, 7, 0, 8, 8, 0, 2, 2, 1, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0569_valid : lpqSparseCertificateCheck lpqK7Order9Cert0569 = true := by
  decide +kernel

theorem lpqK7Order9Cert0569_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0569 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0569_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0569.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0569 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0569 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0569 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0569 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0569 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0569 lpqK7Order9Cert0569_semantic_valid) s

theorem lpqK7Order9Cert0569_real_primal_bound (x : Fin lpqK7Order9Cert0569.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0569 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0569 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0569 lpqK7Order9Cert0569_valid x h

def lpqK7Order9Cert0570 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1399,
  edges := [(0, 7), (0, 8), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 8, 7, 8, 7, 2, 4, 0, 0, 8, 1, 8, 6, 6, 3, 1, 4, 1, 7, 8, 2, 5, 5, 2, 3, 2, 2, 8, 6, 5, 3, 5, 3, 3, 2, 3, 7, 6, 5, 5, 4, 4, 4, 4, 2, 7, 8, 5, 5, 5, 5, 3, 2, 2, 8, 6, 8, 6, 6, 3, 6, 4, 1, 7, 8, 7, 8, 7, 2, 4, 7, 0, 8, 8, 8, 8, 7, 2, 1, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0570_valid : lpqSparseCertificateCheck lpqK7Order9Cert0570 = true := by
  decide +kernel

theorem lpqK7Order9Cert0570_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0570 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0570_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0570.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0570 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0570 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0570 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0570 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0570 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0570 lpqK7Order9Cert0570_semantic_valid) s

theorem lpqK7Order9Cert0570_real_primal_bound (x : Fin lpqK7Order9Cert0570.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0570 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0570 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0570 lpqK7Order9Cert0570_valid x h

def lpqK7Order9Cert0571 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1400,
  edges := [(0, 6), (0, 8), (1, 5), (1, 8), (2, 4), (2, 6), (2, 8), (3, 4), (3, 5), (3, 8), (4, 7), (5, 7), (6, 7), (7, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 2, 1, 2, 0, 2, 2, 3, 1, 3, 2, 1, 2, 2, 0, 2, 1, 3, 1, 2, 1, 2, 2, 2, 0, 1, 1, 3, 2, 1, 3, 3, 1, 1, 0, 2, 2, 1, 2, 3, 1, 3, 1, 2, 0, 2, 1, 2, 1, 3, 1, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 1, 0],
  parents := [0, 8, 6, 8, 2, 7, 0, 6, 0, 8, 1, 8, 5, 3, 1, 7, 5, 1, 6, 8, 2, 4, 2, 3, 2, 4, 2, 8, 5, 4, 3, 3, 3, 2, 4, 3, 6, 8, 4, 4, 4, 3, 2, 4, 2, 8, 5, 8, 5, 3, 5, 7, 5, 1, 6, 8, 6, 8, 2, 7, 6, 6, 0, 6, 5, 4, 4, 7, 7, 7, 7, 7, 8, 8, 8, 8, 2, 1, 0, 8, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0571_valid : lpqSparseCertificateCheck lpqK7Order9Cert0571 = true := by
  decide +kernel

theorem lpqK7Order9Cert0571_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0571 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0571_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0571.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0571 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0571 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0571 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0571 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0571 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0571 lpqK7Order9Cert0571_semantic_valid) s

theorem lpqK7Order9Cert0571_real_primal_bound (x : Fin lpqK7Order9Cert0571.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0571 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0571 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0571 lpqK7Order9Cert0571_valid x h

def lpqK7Order9Cert0572 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1401,
  edges := [(0, 4), (1, 4), (1, 7), (1, 8), (2, 3), (2, 5), (2, 6), (3, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 2, 1, 4, 4, 3, 3, 2, 0, 3, 2, 1, 2, 2, 1, 1, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 1, 0, 1, 2, 2, 3, 3, 1, 1, 2, 1, 0, 3, 3, 2, 2, 4, 2, 1, 2, 3, 0, 2, 1, 1, 4, 2, 1, 2, 3, 2, 0, 1, 1, 3, 1, 2, 3, 2, 1, 1, 0, 2, 3, 1, 2, 3, 2, 1, 1, 2, 0],
  parents := [0, 4, 3, 4, 0, 7, 7, 1, 1, 4, 1, 3, 4, 1, 7, 7, 1, 1, 4, 4, 2, 2, 3, 2, 2, 5, 5, 4, 4, 3, 3, 3, 2, 2, 5, 5, 4, 4, 3, 4, 4, 7, 7, 1, 1, 4, 7, 5, 2, 3, 5, 2, 5, 5, 4, 7, 6, 2, 3, 2, 6, 6, 6, 4, 7, 5, 4, 1, 7, 7, 7, 1, 4, 8, 5, 4, 1, 8, 8, 1, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0572_valid : lpqSparseCertificateCheck lpqK7Order9Cert0572 = true := by
  decide +kernel

theorem lpqK7Order9Cert0572_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0572 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0572_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0572.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0572 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0572 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0572 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0572 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0572 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0572 lpqK7Order9Cert0572_semantic_valid) s

theorem lpqK7Order9Cert0572_real_primal_bound (x : Fin lpqK7Order9Cert0572.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0572 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0572 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0572 lpqK7Order9Cert0572_valid x h

def lpqK7Order9Cert0573 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1402,
  edges := [(0, 6), (1, 5), (1, 7), (1, 8), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (3, 8), (4, 6), (5, 6)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 4, 4, 3, 0, 2, 2, 3, 1, 2, 1, 1, 3, 2, 0, 2, 1, 3, 2, 1, 1, 3, 2, 2, 0, 1, 1, 2, 1, 1, 2, 3, 1, 1, 0, 2, 1, 2, 2, 2, 1, 3, 1, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 3, 3, 4, 1, 1, 1, 2, 2, 3, 0, 2, 4, 1, 1, 1, 2, 2, 3, 2, 0],
  parents := [0, 5, 4, 4, 6, 6, 0, 2, 2, 6, 1, 7, 5, 3, 1, 5, 1, 1, 6, 7, 2, 4, 2, 3, 4, 2, 2, 6, 5, 4, 3, 3, 3, 4, 3, 3, 6, 7, 4, 4, 4, 3, 4, 2, 2, 6, 5, 7, 5, 3, 5, 5, 1, 1, 6, 5, 4, 4, 6, 6, 6, 2, 2, 6, 7, 7, 7, 2, 1, 5, 7, 1, 6, 8, 8, 8, 2, 1, 5, 1, 8],
  demands := [(0, 7), (0, 8)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0573_valid : lpqSparseCertificateCheck lpqK7Order9Cert0573 = true := by
  decide +kernel

theorem lpqK7Order9Cert0573_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0573 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0573_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0573.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0573 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0573 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0573 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0573 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0573 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0573 lpqK7Order9Cert0573_semantic_valid) s

theorem lpqK7Order9Cert0573_real_primal_bound (x : Fin lpqK7Order9Cert0573.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0573 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0573 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0573 lpqK7Order9Cert0573_valid x h

def lpqK7Order9Cert0574 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1403,
  edges := [(0, 5), (0, 7), (0, 8), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 1, 2, 1, 1, 3, 0, 3, 2, 1, 2, 1, 2, 2, 2, 3, 0, 1, 2, 3, 2, 1, 1, 3, 2, 1, 0, 3, 2, 1, 2, 2, 2, 1, 2, 3, 0, 1, 2, 1, 1, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 3, 3, 1, 2, 1, 2, 1, 2, 3, 0, 2, 1, 2, 1, 2, 1, 2, 3, 2, 0],
  parents := [0, 4, 7, 6, 5, 0, 5, 0, 0, 5, 1, 7, 6, 1, 4, 1, 4, 4, 7, 6, 2, 2, 7, 6, 3, 2, 2, 7, 6, 3, 3, 7, 6, 3, 2, 2, 5, 4, 7, 6, 4, 4, 1, 4, 4, 5, 4, 7, 6, 5, 5, 5, 0, 0, 5, 6, 3, 6, 1, 6, 6, 4, 4, 7, 4, 7, 2, 7, 0, 5, 7, 0, 8, 4, 8, 2, 8, 0, 5, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0574_valid : lpqSparseCertificateCheck lpqK7Order9Cert0574 = true := by
  decide +kernel

theorem lpqK7Order9Cert0574_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0574 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0574_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0574.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0574 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0574 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0574 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0574 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0574 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0574 lpqK7Order9Cert0574_semantic_valid) s

theorem lpqK7Order9Cert0574_real_primal_bound (x : Fin lpqK7Order9Cert0574.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0574 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0574 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0574 lpqK7Order9Cert0574_valid x h

def lpqK7Order9Cert0575 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1404,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 6), (2, 7), (2, 8), (3, 5), (3, 7), (3, 8), (4, 5), (4, 6), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 3, 3, 1, 1, 4, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 1, 3, 1, 3, 1, 3, 1, 1, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 3, 2, 0, 0, 7, 1, 6, 5, 5, 1, 1, 3, 3, 7, 6, 2, 7, 6, 1, 2, 2, 2, 7, 5, 7, 3, 5, 3, 1, 3, 3, 8, 5, 6, 5, 4, 4, 4, 3, 4, 7, 5, 6, 5, 5, 5, 1, 3, 3, 7, 6, 6, 5, 6, 1, 6, 2, 2, 7, 6, 7, 7, 8, 3, 2, 7, 0, 8, 6, 8, 8, 8, 3, 2, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0575_valid : lpqSparseCertificateCheck lpqK7Order9Cert0575 = true := by
  decide +kernel

theorem lpqK7Order9Cert0575_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0575 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0575_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0575.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0575 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0575 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0575 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0575 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0575 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0575 lpqK7Order9Cert0575_semantic_valid) s

theorem lpqK7Order9Cert0575_real_primal_bound (x : Fin lpqK7Order9Cert0575.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0575 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0575 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0575 lpqK7Order9Cert0575_valid x h

end Erdos23
