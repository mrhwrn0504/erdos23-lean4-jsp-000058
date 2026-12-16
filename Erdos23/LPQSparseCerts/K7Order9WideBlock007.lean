module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqK7Order9Cert0336 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 922,
  edges := [(0, 4), (0, 7), (0, 8), (1, 3), (1, 4), (2, 3), (2, 4), (2, 7), (2, 8), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 4, 4, 1, 1, 2, 0, 2, 1, 1, 2, 2, 3, 3, 2, 2, 0, 1, 1, 2, 2, 1, 1, 3, 1, 1, 0, 2, 1, 1, 2, 2, 1, 1, 1, 2, 0, 3, 3, 2, 2, 4, 2, 2, 1, 3, 0, 2, 3, 3, 4, 2, 2, 1, 3, 2, 0, 3, 3, 1, 3, 1, 2, 2, 3, 3, 0, 2, 1, 3, 1, 2, 2, 3, 3, 2, 0],
  parents := [0, 4, 4, 1, 0, 3, 3, 0, 0, 4, 1, 3, 1, 1, 3, 3, 2, 2, 4, 3, 2, 2, 2, 3, 3, 2, 2, 4, 3, 3, 3, 1, 3, 3, 2, 2, 4, 4, 4, 1, 4, 3, 3, 0, 0, 4, 3, 3, 5, 1, 5, 3, 2, 2, 4, 3, 3, 6, 1, 3, 6, 2, 2, 7, 4, 7, 2, 0, 3, 3, 7, 0, 8, 4, 8, 2, 0, 3, 3, 0, 8],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0336_valid : lpqSparseCertificateCheck lpqK7Order9Cert0336 = true := by
  decide +kernel

theorem lpqK7Order9Cert0336_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0336 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0336_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0336.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0336 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0336 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0336 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0336 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0336 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0336 lpqK7Order9Cert0336_semantic_valid) s

theorem lpqK7Order9Cert0336_real_primal_bound (x : Fin lpqK7Order9Cert0336.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0336 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0336 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0336 lpqK7Order9Cert0336_valid x h

def lpqK7Order9Cert0337 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 934,
  edges := [(0, 6), (1, 5), (2, 4), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 5, 2, 4, 2, 1, 3, 3, 3, 0, 4, 3, 3, 1, 2, 2, 2, 5, 4, 0, 3, 1, 3, 4, 2, 2, 2, 3, 3, 0, 2, 2, 1, 1, 1, 4, 3, 1, 2, 0, 2, 3, 1, 1, 2, 1, 3, 2, 2, 0, 1, 1, 1, 1, 2, 4, 1, 3, 1, 0, 2, 2, 3, 2, 2, 1, 1, 1, 2, 0, 2, 3, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 5, 4, 6, 7, 6, 0, 3, 3, 6, 1, 4, 6, 7, 1, 5, 5, 5, 6, 5, 2, 7, 2, 7, 3, 4, 4, 6, 5, 4, 3, 7, 6, 3, 3, 3, 6, 5, 4, 7, 4, 7, 3, 4, 4, 6, 5, 4, 6, 7, 5, 5, 5, 5, 6, 5, 4, 6, 7, 6, 6, 3, 3, 6, 5, 4, 7, 7, 7, 3, 7, 3, 6, 5, 4, 8, 8, 8, 3, 3, 8],
  demands := [(0, 4), (1, 2), (2, 6)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0337_valid : lpqSparseCertificateCheck lpqK7Order9Cert0337 = true := by
  decide +kernel

theorem lpqK7Order9Cert0337_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0337 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0337_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0337.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0337 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0337 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0337 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0337 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0337 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0337 lpqK7Order9Cert0337_semantic_valid) s

theorem lpqK7Order9Cert0337_real_primal_bound (x : Fin lpqK7Order9Cert0337.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0337 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0337 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0337 lpqK7Order9Cert0337_valid x h

def lpqK7Order9Cert0338 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 935,
  edges := [(0, 8), (1, 7), (2, 6), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6), (4, 8), (5, 7), (7, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 4, 2, 3, 3, 2, 1, 3, 0, 3, 3, 3, 2, 4, 1, 2, 2, 3, 0, 2, 2, 3, 1, 2, 1, 4, 3, 2, 0, 2, 1, 1, 2, 3, 2, 3, 2, 2, 0, 1, 1, 2, 1, 3, 2, 3, 1, 1, 0, 2, 1, 2, 3, 4, 1, 1, 1, 2, 0, 3, 2, 2, 1, 2, 2, 2, 1, 3, 0, 1, 1, 2, 1, 3, 1, 2, 2, 1, 0],
  parents := [0, 7, 8, 6, 8, 4, 2, 8, 0, 8, 1, 8, 5, 5, 7, 3, 1, 7, 8, 7, 2, 6, 6, 3, 2, 8, 2, 8, 7, 6, 3, 5, 3, 3, 5, 4, 8, 7, 6, 5, 4, 4, 4, 5, 4, 8, 7, 6, 5, 5, 5, 3, 5, 4, 8, 7, 6, 6, 6, 3, 6, 8, 2, 8, 7, 8, 5, 5, 7, 3, 7, 7, 8, 7, 8, 6, 8, 4, 2, 8, 8],
  demands := [(0, 3), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0338_valid : lpqSparseCertificateCheck lpqK7Order9Cert0338 = true := by
  decide +kernel

theorem lpqK7Order9Cert0338_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0338 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0338_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0338.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0338 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0338 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0338 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0338 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0338 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0338 lpqK7Order9Cert0338_semantic_valid) s

theorem lpqK7Order9Cert0338_real_primal_bound (x : Fin lpqK7Order9Cert0338.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0338 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0338 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0338 lpqK7Order9Cert0338_valid x h

def lpqK7Order9Cert0339 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 936,
  edges := [(0, 6), (1, 5), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 5, 3, 3, 2, 4, 1, 2, 2, 5, 0, 2, 4, 5, 1, 4, 3, 3, 3, 2, 0, 2, 3, 1, 2, 1, 1, 3, 4, 2, 0, 1, 3, 2, 1, 1, 2, 5, 3, 1, 0, 4, 1, 2, 2, 4, 1, 1, 3, 4, 0, 3, 2, 2, 1, 4, 2, 2, 1, 3, 0, 1, 1, 2, 3, 1, 1, 2, 2, 1, 0, 2, 2, 3, 1, 1, 2, 2, 1, 2, 0],
  parents := [0, 5, 7, 4, 6, 2, 0, 6, 6, 6, 1, 5, 7, 3, 1, 7, 2, 2, 6, 5, 2, 7, 3, 2, 7, 2, 2, 6, 5, 7, 3, 3, 2, 4, 3, 3, 6, 5, 7, 4, 4, 2, 4, 3, 3, 6, 5, 5, 7, 3, 5, 7, 2, 2, 6, 5, 7, 4, 6, 2, 6, 6, 6, 6, 5, 7, 7, 3, 2, 7, 7, 2, 6, 5, 8, 8, 3, 2, 8, 2, 8],
  demands := [(0, 5), (1, 3), (1, 6), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0339_valid : lpqSparseCertificateCheck lpqK7Order9Cert0339 = true := by
  decide +kernel

theorem lpqK7Order9Cert0339_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0339 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0339_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0339.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0339 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0339 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0339 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0339 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0339 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0339 lpqK7Order9Cert0339_semantic_valid) s

theorem lpqK7Order9Cert0339_real_primal_bound (x : Fin lpqK7Order9Cert0339.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0339 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0339 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0339 lpqK7Order9Cert0339_valid x h

def lpqK7Order9Cert0340 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 937,
  edges := [(0, 6), (1, 5), (2, 5), (2, 7), (2, 8), (3, 4), (3, 7), (3, 8), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 0, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 2, 2, 1, 2, 2, 3, 0, 2, 4, 3, 1, 2, 3, 3, 3, 2, 0, 2, 3, 1, 2, 1, 1, 3, 4, 2, 0, 1, 3, 2, 1, 1, 2, 3, 3, 1, 0, 2, 1, 2, 2, 2, 1, 1, 3, 2, 0, 1, 2, 2, 1, 2, 2, 2, 1, 1, 0, 1, 1, 2, 3, 1, 1, 2, 2, 1, 0, 2, 2, 3, 1, 1, 2, 2, 1, 2, 0],
  parents := [0, 5, 5, 4, 6, 6, 0, 6, 6, 6, 1, 5, 7, 6, 1, 5, 2, 2, 6, 5, 2, 7, 6, 2, 5, 2, 2, 6, 5, 7, 3, 3, 6, 4, 3, 3, 6, 5, 7, 4, 4, 6, 4, 3, 3, 6, 5, 5, 7, 6, 5, 5, 2, 2, 6, 5, 5, 4, 6, 6, 6, 6, 6, 6, 5, 7, 7, 3, 2, 7, 7, 2, 6, 5, 8, 8, 3, 2, 8, 2, 8],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0340_valid : lpqSparseCertificateCheck lpqK7Order9Cert0340 = true := by
  decide +kernel

theorem lpqK7Order9Cert0340_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0340 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0340_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0340.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0340 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0340 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0340 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0340 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0340 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0340 lpqK7Order9Cert0340_semantic_valid) s

theorem lpqK7Order9Cert0340_real_primal_bound (x : Fin lpqK7Order9Cert0340.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0340 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0340 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0340 lpqK7Order9Cert0340_valid x h

def lpqK7Order9Cert0341 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 942,
  edges := [(0, 6), (1, 5), (2, 3), (2, 6), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 3, 2, 2, 1, 3, 3, 3, 0, 3, 4, 3, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 1, 3, 3, 3, 4, 1, 0, 1, 3, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 1, 2, 3, 2, 0, 1, 1, 1, 1, 2, 1, 2, 1, 1, 0, 2, 2, 3, 2, 3, 2, 1, 1, 2, 0, 2, 3, 2, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 5, 6, 2, 6, 6, 0, 4, 4, 6, 1, 6, 2, 6, 1, 5, 5, 5, 6, 5, 2, 2, 3, 6, 2, 4, 4, 6, 5, 3, 3, 3, 6, 2, 4, 4, 6, 5, 3, 4, 4, 6, 4, 4, 4, 6, 5, 6, 2, 6, 5, 5, 5, 5, 6, 5, 6, 2, 6, 6, 6, 4, 4, 6, 5, 3, 4, 7, 7, 4, 7, 4, 6, 5, 3, 4, 8, 8, 4, 4, 8],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0341_valid : lpqSparseCertificateCheck lpqK7Order9Cert0341 = true := by
  decide +kernel

theorem lpqK7Order9Cert0341_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0341 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0341_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0341.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0341 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0341 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0341 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0341 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0341 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0341 lpqK7Order9Cert0341_semantic_valid) s

theorem lpqK7Order9Cert0341_real_primal_bound (x : Fin lpqK7Order9Cert0341.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0341 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0341 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0341 lpqK7Order9Cert0341_valid x h

def lpqK7Order9Cert0342 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 945,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 4), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 5, 4, 3, 2, 2, 1, 1, 4, 0, 3, 2, 1, 2, 2, 3, 3, 5, 3, 0, 1, 2, 3, 3, 4, 4, 4, 2, 1, 0, 1, 2, 2, 3, 3, 3, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 4, 3, 2, 1, 1, 0, 2, 1, 3, 4, 3, 2, 1, 1, 2, 0],
  parents := [0, 4, 3, 4, 5, 7, 7, 0, 0, 7, 1, 3, 4, 1, 4, 4, 5, 5, 7, 4, 2, 2, 3, 4, 4, 5, 5, 7, 4, 3, 3, 3, 4, 4, 5, 5, 7, 4, 3, 4, 4, 4, 4, 5, 5, 7, 4, 3, 4, 5, 5, 4, 5, 5, 7, 4, 3, 4, 6, 4, 6, 6, 6, 7, 4, 3, 4, 5, 7, 7, 7, 0, 8, 4, 3, 4, 5, 8, 8, 0, 8],
  demands := [(0, 1), (0, 3), (2, 7), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(6, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0342_valid : lpqSparseCertificateCheck lpqK7Order9Cert0342 = true := by
  decide +kernel

theorem lpqK7Order9Cert0342_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0342 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0342_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0342.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0342 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0342 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0342 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0342 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0342 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0342 lpqK7Order9Cert0342_semantic_valid) s

theorem lpqK7Order9Cert0342_real_primal_bound (x : Fin lpqK7Order9Cert0342.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0342 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0342 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0342 lpqK7Order9Cert0342_valid x h

def lpqK7Order9Cert0343 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 947,
  edges := [(0, 3), (1, 2), (2, 3), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 3, 3, 2, 2, 2, 3, 0, 1, 2, 4, 4, 3, 3, 3, 2, 1, 0, 1, 3, 3, 2, 2, 2, 1, 2, 1, 0, 2, 2, 1, 1, 1, 3, 4, 3, 2, 0, 2, 1, 1, 1, 3, 4, 3, 2, 2, 0, 1, 1, 1, 2, 3, 2, 1, 1, 1, 0, 2, 2, 2, 3, 2, 1, 1, 1, 2, 0, 2, 2, 3, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 0, 6, 6, 3, 3, 3, 3, 1, 1, 2, 6, 6, 3, 3, 3, 3, 2, 2, 2, 6, 6, 3, 3, 3, 3, 2, 3, 3, 6, 6, 3, 3, 3, 3, 2, 3, 6, 4, 6, 4, 4, 4, 3, 2, 3, 6, 6, 5, 5, 5, 5, 3, 2, 3, 6, 6, 6, 6, 3, 3, 3, 2, 3, 7, 7, 7, 3, 7, 3, 3, 2, 3, 8, 8, 8, 3, 3, 8],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [(3, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0343_valid : lpqSparseCertificateCheck lpqK7Order9Cert0343 = true := by
  decide +kernel

theorem lpqK7Order9Cert0343_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0343 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0343_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0343.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0343 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0343 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0343 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0343 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0343 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0343 lpqK7Order9Cert0343_semantic_valid) s

theorem lpqK7Order9Cert0343_real_primal_bound (x : Fin lpqK7Order9Cert0343.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0343 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0343 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0343 lpqK7Order9Cert0343_valid x h

def lpqK7Order9Cert0344 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 948,
  edges := [(0, 3), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 2, 2, 3, 3, 3, 3, 0, 1, 2, 3, 3, 4, 4, 4, 2, 1, 0, 1, 2, 2, 3, 3, 3, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 4, 3, 2, 1, 1, 0, 2, 2, 3, 4, 3, 2, 1, 1, 2, 0, 2, 3, 4, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 0, 3, 3, 4, 4, 4, 3, 1, 1, 2, 3, 3, 4, 4, 4, 3, 2, 2, 2, 3, 3, 4, 4, 4, 3, 2, 3, 3, 3, 3, 4, 4, 4, 3, 2, 3, 4, 4, 3, 4, 4, 4, 3, 2, 3, 5, 3, 5, 5, 5, 5, 3, 2, 3, 4, 6, 6, 6, 4, 4, 3, 2, 3, 4, 7, 7, 4, 7, 4, 3, 2, 3, 4, 8, 8, 4, 4, 8],
  demands := [(1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(3, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0344_valid : lpqSparseCertificateCheck lpqK7Order9Cert0344 = true := by
  decide +kernel

theorem lpqK7Order9Cert0344_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0344 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0344_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0344.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0344 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0344 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0344 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0344 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0344 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0344 lpqK7Order9Cert0344_semantic_valid) s

theorem lpqK7Order9Cert0344_real_primal_bound (x : Fin lpqK7Order9Cert0344.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0344 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0344 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0344 lpqK7Order9Cert0344_valid x h

def lpqK7Order9Cert0345 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 950,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 3, 1, 1, 1, 4, 0, 3, 2, 2, 1, 3, 3, 3, 3, 3, 0, 3, 1, 2, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1, 1, 1, 3, 1, 2, 1, 1, 0, 2, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 2, 1, 3, 2, 1, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 5, 4, 6, 6, 3, 0, 0, 0, 6, 1, 4, 5, 5, 1, 3, 3, 3, 6, 5, 2, 5, 2, 4, 4, 4, 4, 6, 5, 4, 3, 5, 3, 3, 3, 3, 6, 5, 4, 5, 4, 4, 4, 4, 4, 6, 5, 4, 5, 5, 5, 3, 3, 3, 6, 5, 4, 6, 6, 3, 6, 0, 0, 7, 5, 4, 7, 7, 3, 0, 7, 0, 8, 5, 4, 8, 8, 3, 0, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0345_valid : lpqSparseCertificateCheck lpqK7Order9Cert0345 = true := by
  decide +kernel

theorem lpqK7Order9Cert0345_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0345 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0345_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0345.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0345 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0345 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0345 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0345 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0345 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0345 lpqK7Order9Cert0345_semantic_valid) s

theorem lpqK7Order9Cert0345_real_primal_bound (x : Fin lpqK7Order9Cert0345.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0345 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0345 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0345 lpqK7Order9Cert0345_valid x h

def lpqK7Order9Cert0346 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 953,
  edges := [(0, 6), (1, 5), (2, 4), (2, 7), (2, 8), (3, 4), (3, 6), (3, 7), (3, 8), (4, 5), (5, 6)],
  sideColors := [0, 1, 0, 0, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 2, 3, 2, 1, 3, 3, 3, 0, 3, 3, 2, 1, 2, 4, 4, 4, 3, 0, 2, 1, 2, 3, 1, 1, 2, 3, 2, 0, 1, 2, 1, 1, 1, 3, 2, 1, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 1, 0, 1, 3, 3, 1, 2, 3, 1, 2, 1, 0, 2, 2, 3, 4, 1, 1, 2, 3, 2, 0, 2, 3, 4, 1, 1, 2, 3, 2, 2, 0],
  parents := [0, 5, 4, 6, 3, 6, 0, 3, 3, 6, 1, 4, 4, 5, 1, 5, 2, 2, 6, 5, 2, 4, 2, 4, 3, 2, 2, 6, 5, 4, 3, 3, 4, 3, 3, 3, 6, 5, 4, 4, 4, 4, 3, 2, 2, 6, 5, 4, 4, 5, 5, 5, 2, 2, 6, 5, 4, 6, 3, 6, 6, 3, 3, 6, 5, 7, 7, 2, 4, 3, 7, 2, 6, 5, 8, 8, 2, 4, 3, 2, 8],
  demands := [(0, 2), (1, 7), (1, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0346_valid : lpqSparseCertificateCheck lpqK7Order9Cert0346 = true := by
  decide +kernel

theorem lpqK7Order9Cert0346_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0346 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0346_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0346.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0346 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0346 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0346 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0346 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0346 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0346 lpqK7Order9Cert0346_semantic_valid) s

theorem lpqK7Order9Cert0346_real_primal_bound (x : Fin lpqK7Order9Cert0346.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0346 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0346 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0346 lpqK7Order9Cert0346_valid x h

def lpqK7Order9Cert0347 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 954,
  edges := [(0, 7), (1, 6), (2, 7), (2, 8), (3, 5), (3, 8), (4, 5), (4, 7), (4, 8), (5, 6), (6, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 4, 2, 3, 4, 1, 3, 5, 0, 3, 3, 3, 2, 1, 4, 2, 2, 3, 0, 2, 2, 3, 2, 1, 1, 4, 3, 2, 0, 2, 1, 2, 3, 1, 2, 3, 2, 2, 0, 1, 2, 1, 1, 3, 2, 3, 1, 1, 0, 1, 2, 2, 4, 1, 2, 2, 2, 1, 0, 3, 1, 1, 4, 1, 3, 1, 2, 3, 0, 2, 3, 2, 1, 1, 1, 2, 1, 2, 0],
  parents := [0, 6, 7, 8, 7, 4, 8, 0, 2, 7, 1, 8, 5, 5, 6, 1, 4, 6, 7, 6, 2, 8, 7, 4, 8, 2, 2, 7, 6, 8, 3, 5, 3, 5, 4, 3, 7, 6, 7, 5, 4, 4, 5, 4, 4, 7, 6, 8, 5, 5, 5, 5, 4, 3, 7, 6, 8, 5, 5, 6, 6, 4, 6, 7, 6, 7, 8, 7, 4, 8, 7, 2, 7, 6, 8, 8, 8, 3, 8, 2, 8],
  demands := [(0, 3), (0, 6), (1, 7)],
  weights := [25, 25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0347_valid : lpqSparseCertificateCheck lpqK7Order9Cert0347 = true := by
  decide +kernel

theorem lpqK7Order9Cert0347_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0347 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0347_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0347.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0347 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0347 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0347 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0347 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0347 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0347 lpqK7Order9Cert0347_semantic_valid) s

theorem lpqK7Order9Cert0347_real_primal_bound (x : Fin lpqK7Order9Cert0347.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0347 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0347 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0347 lpqK7Order9Cert0347_valid x h

def lpqK7Order9Cert0348 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 955,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 7), (2, 8), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 2, 1, 3, 3, 3, 0, 3, 2, 1, 1, 2, 2, 2, 4, 3, 0, 1, 2, 2, 3, 1, 1, 3, 2, 1, 0, 3, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 1, 3, 3, 1, 2, 3, 2, 1, 1, 0, 2, 2, 3, 2, 1, 2, 1, 3, 2, 0, 2, 3, 2, 1, 2, 1, 3, 2, 2, 0],
  parents := [0, 4, 7, 5, 6, 6, 0, 4, 4, 6, 1, 7, 5, 1, 1, 4, 4, 4, 6, 5, 2, 2, 7, 3, 5, 2, 2, 6, 5, 3, 3, 7, 3, 5, 2, 2, 6, 4, 7, 5, 4, 1, 4, 4, 4, 6, 5, 3, 5, 1, 5, 5, 4, 4, 6, 4, 7, 5, 6, 6, 6, 4, 4, 6, 4, 7, 2, 7, 3, 4, 7, 2, 6, 4, 8, 2, 8, 3, 4, 2, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0348_valid : lpqSparseCertificateCheck lpqK7Order9Cert0348 = true := by
  decide +kernel

theorem lpqK7Order9Cert0348_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0348 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0348_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0348.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0348 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0348 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0348 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0348 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0348 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0348 lpqK7Order9Cert0348_semantic_valid) s

theorem lpqK7Order9Cert0348_real_primal_bound (x : Fin lpqK7Order9Cert0348.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0348 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0348 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0348 lpqK7Order9Cert0348_valid x h

def lpqK7Order9Cert0349 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 956,
  edges := [(0, 3), (1, 5), (1, 7), (1, 8), (2, 4), (2, 6), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6)],
  sideColors := [0, 0, 1, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 1, 4, 3, 2, 5, 5, 4, 0, 3, 3, 2, 1, 2, 1, 1, 3, 3, 0, 2, 1, 2, 1, 2, 2, 1, 3, 2, 0, 3, 2, 1, 4, 4, 4, 2, 1, 3, 0, 1, 2, 1, 1, 3, 1, 2, 2, 1, 0, 1, 2, 2, 2, 2, 1, 1, 2, 1, 0, 3, 3, 5, 1, 2, 4, 1, 2, 3, 0, 2, 5, 1, 2, 4, 1, 2, 3, 2, 0],
  parents := [0, 5, 6, 0, 2, 6, 3, 4, 4, 3, 1, 4, 6, 5, 1, 5, 1, 1, 3, 5, 2, 6, 2, 4, 2, 4, 4, 3, 5, 6, 3, 2, 6, 3, 4, 4, 3, 5, 4, 6, 4, 4, 2, 4, 4, 3, 5, 4, 6, 5, 5, 5, 1, 1, 3, 5, 6, 6, 2, 6, 6, 4, 4, 3, 7, 4, 6, 7, 1, 5, 7, 1, 3, 8, 4, 6, 8, 1, 5, 1, 8],
  demands := [(0, 1), (0, 4), (3, 7), (3, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(251, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0349_valid : lpqSparseCertificateCheck lpqK7Order9Cert0349 = true := by
  decide +kernel

theorem lpqK7Order9Cert0349_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0349 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0349_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0349.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0349 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0349 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0349 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0349 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0349 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0349 lpqK7Order9Cert0349_semantic_valid) s

theorem lpqK7Order9Cert0349_real_primal_bound (x : Fin lpqK7Order9Cert0349.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0349 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0349 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0349 lpqK7Order9Cert0349_valid x h

def lpqK7Order9Cert0350 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 957,
  edges := [(0, 5), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 4), (3, 6), (4, 5), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 1, 2, 3, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 4, 3, 0, 1, 2, 3, 2, 1, 1, 3, 2, 1, 0, 1, 2, 1, 2, 2, 2, 1, 2, 1, 0, 1, 2, 3, 3, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 3, 2, 1, 2, 3, 2, 1, 0, 2, 3, 2, 1, 2, 3, 2, 1, 2, 0],
  parents := [0, 4, 3, 4, 5, 0, 5, 6, 6, 5, 1, 3, 4, 1, 4, 1, 6, 6, 5, 4, 2, 2, 3, 4, 3, 2, 2, 5, 4, 3, 3, 3, 4, 3, 2, 2, 5, 4, 3, 4, 4, 4, 1, 6, 6, 5, 4, 3, 4, 5, 5, 5, 6, 6, 5, 6, 3, 6, 1, 6, 6, 6, 6, 5, 6, 7, 2, 3, 6, 7, 7, 2, 5, 6, 8, 2, 3, 6, 8, 2, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0350_valid : lpqSparseCertificateCheck lpqK7Order9Cert0350 = true := by
  decide +kernel

theorem lpqK7Order9Cert0350_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0350 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0350_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0350.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0350 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0350 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0350 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0350 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0350 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0350 lpqK7Order9Cert0350_semantic_valid) s

theorem lpqK7Order9Cert0350_real_primal_bound (x : Fin lpqK7Order9Cert0350.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0350 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0350 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0350 lpqK7Order9Cert0350_valid x h

def lpqK7Order9Cert0351 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 965,
  edges := [(0, 5), (1, 4), (2, 3), (2, 7), (2, 8), (3, 6), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 4, 3, 4, 1, 2, 3, 3, 5, 0, 3, 4, 1, 4, 3, 2, 2, 4, 3, 0, 1, 2, 3, 2, 1, 1, 3, 4, 1, 0, 3, 2, 1, 2, 2, 4, 1, 2, 3, 0, 3, 2, 1, 1, 1, 4, 3, 2, 3, 0, 1, 2, 2, 2, 3, 2, 1, 2, 1, 0, 1, 1, 3, 2, 1, 2, 1, 2, 1, 0, 2, 3, 2, 1, 2, 1, 2, 1, 2, 0],
  parents := [0, 4, 3, 6, 7, 0, 5, 6, 6, 5, 1, 7, 2, 1, 6, 7, 4, 4, 5, 4, 2, 2, 7, 6, 3, 2, 2, 5, 4, 3, 3, 7, 6, 3, 2, 2, 5, 4, 7, 2, 4, 6, 7, 4, 4, 5, 4, 3, 6, 7, 5, 5, 6, 6, 5, 4, 3, 6, 7, 6, 6, 6, 6, 5, 4, 7, 2, 7, 6, 7, 7, 2, 5, 4, 8, 2, 8, 6, 8, 2, 8],
  demands := [(0, 2), (0, 4), (1, 3), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(254, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0351_valid : lpqSparseCertificateCheck lpqK7Order9Cert0351 = true := by
  decide +kernel

theorem lpqK7Order9Cert0351_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0351 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0351_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0351.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0351 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0351 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0351 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0351 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0351 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0351 lpqK7Order9Cert0351_semantic_valid) s

theorem lpqK7Order9Cert0351_real_primal_bound (x : Fin lpqK7Order9Cert0351.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0351 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0351 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0351 lpqK7Order9Cert0351_valid x h

def lpqK7Order9Cert0352 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 966,
  edges := [(0, 5), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 1, 2, 5, 5, 4, 0, 2, 3, 1, 3, 2, 1, 1, 4, 2, 0, 1, 3, 3, 2, 1, 1, 3, 3, 1, 0, 2, 2, 1, 2, 2, 3, 1, 3, 2, 0, 2, 1, 2, 2, 1, 3, 3, 2, 2, 0, 1, 4, 4, 2, 2, 2, 1, 1, 1, 0, 3, 3, 5, 1, 1, 2, 2, 4, 3, 0, 2, 5, 1, 1, 2, 2, 4, 3, 2, 0],
  parents := [0, 4, 3, 6, 6, 0, 5, 2, 2, 5, 1, 7, 6, 1, 6, 4, 1, 1, 5, 7, 2, 2, 6, 6, 3, 2, 2, 5, 7, 3, 3, 6, 6, 3, 2, 2, 5, 4, 7, 6, 4, 6, 4, 1, 1, 5, 4, 3, 6, 6, 5, 5, 2, 2, 5, 4, 3, 6, 6, 6, 6, 2, 2, 5, 7, 7, 2, 1, 6, 4, 7, 1, 5, 8, 8, 2, 1, 6, 4, 1, 8],
  demands := [(0, 1), (0, 2), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(239, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0352_valid : lpqSparseCertificateCheck lpqK7Order9Cert0352 = true := by
  decide +kernel

theorem lpqK7Order9Cert0352_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0352 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0352_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0352.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0352 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0352 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0352 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0352 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0352 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0352 lpqK7Order9Cert0352_semantic_valid) s

theorem lpqK7Order9Cert0352_real_primal_bound (x : Fin lpqK7Order9Cert0352.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0352 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0352 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0352 lpqK7Order9Cert0352_valid x h

def lpqK7Order9Cert0353 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 967,
  edges := [(0, 4), (1, 7), (1, 8), (2, 6), (2, 8), (3, 6), (3, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 5, 1, 3, 4, 4, 2, 3, 0, 2, 2, 2, 2, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 5, 2, 2, 0, 4, 2, 1, 1, 3, 1, 2, 2, 4, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 0, 1, 1, 1, 4, 3, 1, 1, 3, 1, 0, 2, 2, 4, 1, 3, 1, 3, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 8, 8, 7, 0, 8, 2, 1, 4, 4, 1, 8, 7, 8, 7, 3, 1, 1, 4, 8, 2, 6, 8, 6, 2, 3, 2, 4, 7, 6, 3, 8, 6, 3, 3, 2, 4, 8, 8, 7, 4, 8, 2, 1, 4, 4, 7, 6, 6, 8, 5, 5, 5, 5, 4, 8, 6, 6, 8, 6, 6, 3, 2, 4, 7, 8, 7, 8, 7, 3, 7, 1, 4, 8, 8, 7, 8, 8, 2, 1, 8],
  demands := [(0, 6), (0, 7), (3, 4)],
  weights := [25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0353_valid : lpqSparseCertificateCheck lpqK7Order9Cert0353 = true := by
  decide +kernel

theorem lpqK7Order9Cert0353_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0353 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0353_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0353.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0353 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0353 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0353 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0353 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0353 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0353 lpqK7Order9Cert0353_semantic_valid) s

theorem lpqK7Order9Cert0353_real_primal_bound (x : Fin lpqK7Order9Cert0353.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0353 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0353 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0353 lpqK7Order9Cert0353_valid x h

def lpqK7Order9Cert0354 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 969,
  edges := [(0, 5), (1, 4), (1, 7), (1, 8), (2, 3), (2, 7), (2, 8), (3, 6), (4, 6), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 4, 3, 3, 1, 2, 3, 3, 4, 0, 2, 3, 1, 3, 2, 1, 1, 4, 2, 0, 1, 3, 3, 2, 1, 1, 3, 3, 1, 0, 2, 2, 1, 2, 2, 3, 1, 3, 2, 0, 2, 1, 2, 2, 1, 3, 3, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 0, 1, 1, 3, 1, 1, 2, 2, 2, 1, 0, 2, 3, 1, 1, 2, 2, 2, 1, 2, 0],
  parents := [0, 4, 3, 6, 6, 0, 5, 6, 6, 5, 1, 7, 6, 1, 6, 4, 1, 1, 5, 7, 2, 2, 6, 6, 3, 2, 2, 5, 7, 3, 3, 6, 6, 3, 2, 2, 5, 4, 7, 6, 4, 6, 4, 1, 1, 5, 4, 3, 6, 6, 5, 5, 6, 6, 5, 4, 3, 6, 6, 6, 6, 6, 6, 5, 7, 7, 2, 1, 6, 7, 7, 1, 5, 8, 8, 2, 1, 6, 8, 1, 8],
  demands := [(0, 1), (0, 2)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0354_valid : lpqSparseCertificateCheck lpqK7Order9Cert0354 = true := by
  decide +kernel

theorem lpqK7Order9Cert0354_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0354 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0354_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0354.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0354 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0354 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0354 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0354 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0354 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0354 lpqK7Order9Cert0354_semantic_valid) s

theorem lpqK7Order9Cert0354_real_primal_bound (x : Fin lpqK7Order9Cert0354.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0354 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0354 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0354 lpqK7Order9Cert0354_valid x h

def lpqK7Order9Cert0355 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 970,
  edges := [(0, 6), (1, 5), (2, 3), (2, 7), (2, 8), (3, 4), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 2, 1, 3, 3, 3, 0, 3, 4, 3, 1, 2, 2, 2, 4, 3, 0, 1, 2, 2, 3, 1, 1, 3, 4, 1, 0, 1, 3, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 1, 2, 3, 2, 0, 1, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 2, 3, 2, 1, 2, 1, 1, 2, 0, 2, 3, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 5, 3, 4, 6, 6, 0, 4, 4, 6, 1, 7, 4, 6, 1, 5, 5, 5, 6, 5, 2, 2, 3, 7, 4, 2, 2, 6, 5, 3, 3, 3, 7, 4, 2, 2, 6, 5, 3, 4, 4, 6, 4, 4, 4, 6, 5, 7, 4, 6, 5, 5, 5, 5, 6, 5, 3, 4, 6, 6, 6, 4, 4, 6, 5, 7, 2, 7, 7, 4, 7, 2, 6, 5, 8, 2, 8, 8, 4, 2, 8],
  demands := [(0, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0355_valid : lpqSparseCertificateCheck lpqK7Order9Cert0355 = true := by
  decide +kernel

theorem lpqK7Order9Cert0355_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0355 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0355_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0355.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0355 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0355 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0355 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0355 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0355 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0355 lpqK7Order9Cert0355_semantic_valid) s

theorem lpqK7Order9Cert0355_real_primal_bound (x : Fin lpqK7Order9Cert0355.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0355 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0355 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0355 lpqK7Order9Cert0355_valid x h

def lpqK7Order9Cert0356 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 971,
  edges := [(0, 7), (0, 8), (1, 4), (2, 3), (3, 7), (3, 8), (4, 5), (4, 6), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 1, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 3, 2, 2, 1, 1, 4, 0, 5, 4, 1, 2, 2, 3, 3, 3, 5, 0, 1, 4, 3, 3, 2, 2, 2, 4, 1, 0, 3, 2, 2, 1, 1, 3, 1, 4, 3, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 2, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 2, 1, 2, 1, 1, 0, 2, 1, 3, 2, 1, 2, 1, 1, 2, 0],
  parents := [0, 4, 3, 7, 5, 7, 7, 0, 0, 7, 1, 3, 7, 1, 4, 4, 5, 5, 7, 4, 2, 2, 5, 7, 7, 3, 3, 7, 4, 3, 3, 5, 7, 7, 3, 3, 7, 4, 3, 7, 4, 4, 4, 5, 5, 7, 4, 3, 7, 5, 5, 4, 5, 5, 7, 4, 3, 7, 6, 4, 6, 6, 6, 7, 4, 3, 7, 5, 7, 7, 7, 0, 8, 4, 3, 8, 5, 8, 8, 0, 8],
  demands := [(0, 1), (1, 3), (2, 4)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0356_valid : lpqSparseCertificateCheck lpqK7Order9Cert0356 = true := by
  decide +kernel

theorem lpqK7Order9Cert0356_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0356 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0356_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0356.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0356 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0356 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0356 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0356 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0356 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0356 lpqK7Order9Cert0356_semantic_valid) s

theorem lpqK7Order9Cert0356_real_primal_bound (x : Fin lpqK7Order9Cert0356.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0356 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0356 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0356 lpqK7Order9Cert0356_valid x h

def lpqK7Order9Cert0357 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 972,
  edges := [(0, 6), (1, 7), (1, 8), (2, 5), (2, 8), (3, 5), (3, 7), (4, 5), (4, 7), (4, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 3, 4, 1, 2, 2, 3, 0, 2, 2, 2, 3, 2, 1, 1, 3, 2, 0, 2, 2, 1, 2, 3, 1, 3, 2, 2, 0, 2, 1, 2, 1, 3, 3, 2, 2, 2, 0, 1, 2, 1, 1, 4, 3, 1, 1, 1, 0, 3, 2, 2, 1, 2, 2, 2, 2, 3, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 2, 2, 1, 1, 3, 1, 2, 1, 2, 0],
  parents := [0, 7, 8, 7, 7, 3, 0, 6, 6, 6, 1, 8, 7, 7, 3, 7, 1, 1, 6, 8, 2, 5, 5, 2, 8, 3, 2, 6, 7, 5, 3, 5, 3, 7, 3, 2, 6, 7, 5, 5, 4, 4, 7, 4, 4, 6, 8, 5, 5, 5, 5, 8, 3, 2, 6, 7, 8, 7, 7, 3, 6, 6, 6, 6, 7, 8, 7, 7, 3, 7, 7, 1, 6, 8, 8, 7, 8, 2, 8, 1, 8],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0357_valid : lpqSparseCertificateCheck lpqK7Order9Cert0357 = true := by
  decide +kernel

theorem lpqK7Order9Cert0357_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0357 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0357_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0357.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0357 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0357 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0357 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0357 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0357 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0357 lpqK7Order9Cert0357_semantic_valid) s

theorem lpqK7Order9Cert0357_real_primal_bound (x : Fin lpqK7Order9Cert0357.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0357 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0357 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0357 lpqK7Order9Cert0357_valid x h

def lpqK7Order9Cert0358 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 973,
  edges := [(0, 5), (1, 4), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (4, 7), (4, 8), (5, 6), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 0, 1, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 1, 2, 3, 3, 3, 0, 3, 2, 1, 2, 1, 2, 2, 4, 3, 0, 1, 2, 3, 2, 1, 1, 3, 2, 1, 0, 3, 2, 1, 2, 2, 2, 1, 2, 3, 0, 1, 2, 1, 1, 1, 2, 3, 2, 1, 0, 1, 2, 2, 2, 1, 2, 1, 2, 1, 0, 1, 1, 3, 2, 1, 2, 1, 2, 1, 0, 2, 3, 2, 1, 2, 1, 2, 1, 2, 0],
  parents := [0, 4, 7, 6, 5, 0, 5, 4, 4, 5, 1, 7, 6, 1, 4, 1, 4, 4, 5, 6, 2, 2, 7, 6, 3, 2, 2, 5, 6, 3, 3, 7, 6, 3, 2, 2, 5, 4, 7, 6, 4, 4, 1, 4, 4, 5, 4, 7, 6, 5, 5, 5, 4, 4, 5, 6, 3, 6, 1, 6, 6, 6, 6, 5, 4, 7, 2, 7, 4, 7, 7, 2, 5, 4, 8, 2, 8, 4, 8, 2, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0358_valid : lpqSparseCertificateCheck lpqK7Order9Cert0358 = true := by
  decide +kernel

theorem lpqK7Order9Cert0358_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0358 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0358_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0358.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0358 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0358 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0358 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0358 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0358 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0358 lpqK7Order9Cert0358_semantic_valid) s

theorem lpqK7Order9Cert0358_real_primal_bound (x : Fin lpqK7Order9Cert0358.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0358 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0358 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0358 lpqK7Order9Cert0358_valid x h

def lpqK7Order9Cert0359 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 978,
  edges := [(0, 6), (0, 7), (0, 8), (1, 5), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 3, 1, 1, 1, 4, 0, 5, 2, 4, 1, 3, 3, 3, 3, 5, 0, 3, 1, 4, 2, 2, 2, 2, 2, 3, 0, 2, 1, 1, 1, 1, 2, 4, 1, 2, 0, 3, 1, 1, 1, 3, 1, 4, 1, 3, 0, 2, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 2, 1, 3, 2, 1, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 5, 4, 6, 6, 3, 0, 0, 0, 6, 1, 4, 5, 6, 1, 3, 3, 3, 6, 5, 2, 6, 2, 3, 4, 4, 4, 6, 5, 4, 3, 6, 3, 3, 3, 3, 6, 5, 4, 6, 4, 3, 4, 4, 4, 6, 5, 4, 5, 6, 5, 3, 3, 3, 6, 5, 4, 6, 6, 3, 6, 0, 0, 7, 5, 4, 7, 7, 3, 0, 7, 0, 8, 5, 4, 8, 8, 3, 0, 0, 8],
  demands := [(0, 1), (1, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(17, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0359_valid : lpqSparseCertificateCheck lpqK7Order9Cert0359 = true := by
  decide +kernel

theorem lpqK7Order9Cert0359_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0359 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0359_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0359.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0359 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0359 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0359 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0359 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0359 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0359 lpqK7Order9Cert0359_semantic_valid) s

theorem lpqK7Order9Cert0359_real_primal_bound (x : Fin lpqK7Order9Cert0359.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0359 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0359 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0359 lpqK7Order9Cert0359_valid x h

def lpqK7Order9Cert0360 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 979,
  edges := [(0, 4), (1, 5), (1, 6), (2, 3), (2, 7), (2, 8), (3, 6), (4, 5), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 1, 0, 1, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 5, 1, 2, 4, 3, 3, 3, 0, 3, 2, 2, 1, 1, 2, 2, 4, 3, 0, 1, 3, 2, 2, 1, 1, 5, 2, 1, 0, 4, 3, 1, 2, 2, 1, 2, 3, 4, 0, 1, 3, 2, 2, 2, 1, 2, 3, 1, 0, 2, 1, 1, 4, 1, 2, 1, 3, 2, 0, 1, 1, 3, 2, 1, 2, 2, 1, 1, 0, 2, 3, 2, 1, 2, 2, 1, 1, 2, 0],
  parents := [0, 5, 7, 6, 0, 4, 1, 5, 5, 4, 1, 7, 6, 5, 1, 1, 5, 5, 4, 6, 2, 2, 5, 7, 3, 2, 2, 4, 6, 3, 3, 5, 7, 3, 2, 2, 4, 5, 7, 6, 4, 4, 1, 5, 5, 4, 5, 7, 6, 5, 5, 1, 5, 5, 4, 6, 3, 6, 5, 1, 6, 6, 6, 4, 5, 7, 2, 5, 7, 7, 7, 2, 4, 5, 8, 2, 5, 8, 8, 2, 8],
  demands := [(0, 2), (0, 6), (3, 4)],
  weights := [25, 25, 25],
  dualCuts := [(247, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0360_valid : lpqSparseCertificateCheck lpqK7Order9Cert0360 = true := by
  decide +kernel

theorem lpqK7Order9Cert0360_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0360 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0360_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0360.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0360 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0360 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0360 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0360 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0360 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0360 lpqK7Order9Cert0360_semantic_valid) s

theorem lpqK7Order9Cert0360_real_primal_bound (x : Fin lpqK7Order9Cert0360.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0360 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0360 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0360 lpqK7Order9Cert0360_valid x h

def lpqK7Order9Cert0361 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 981,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (2, 3), (2, 6), (2, 7), (2, 8), (3, 5), (4, 5), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 3, 2, 1, 1, 1, 4, 0, 4, 3, 1, 2, 3, 3, 3, 2, 4, 0, 1, 3, 2, 1, 1, 1, 3, 3, 1, 0, 2, 1, 2, 2, 2, 3, 1, 3, 2, 0, 1, 2, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1, 1, 1, 3, 1, 2, 2, 1, 0, 2, 2, 1, 3, 1, 2, 2, 1, 2, 0, 2, 1, 3, 1, 2, 2, 1, 2, 2, 0],
  parents := [0, 4, 6, 2, 5, 6, 0, 0, 0, 6, 1, 3, 5, 1, 4, 5, 5, 5, 6, 4, 2, 2, 5, 3, 2, 2, 2, 6, 4, 3, 3, 5, 3, 2, 2, 2, 6, 4, 3, 5, 4, 4, 5, 5, 5, 6, 4, 3, 5, 5, 5, 5, 5, 5, 6, 4, 6, 2, 5, 6, 6, 0, 0, 7, 4, 7, 2, 5, 7, 0, 7, 0, 8, 4, 8, 2, 5, 8, 0, 0, 8],
  demands := [(0, 1), (1, 2)],
  weights := [25, 25],
  dualCuts := [(9, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0361_valid : lpqSparseCertificateCheck lpqK7Order9Cert0361 = true := by
  decide +kernel

theorem lpqK7Order9Cert0361_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0361 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0361_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0361.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0361 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0361 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0361 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0361 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0361 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0361 lpqK7Order9Cert0361_semantic_valid) s

theorem lpqK7Order9Cert0361_real_primal_bound (x : Fin lpqK7Order9Cert0361.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0361 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0361 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0361 lpqK7Order9Cert0361_valid x h

def lpqK7Order9Cert0362 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 982,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 4, 3, 2, 2, 1, 1, 1, 3, 0, 3, 2, 1, 1, 2, 2, 2, 4, 3, 0, 1, 2, 2, 3, 3, 3, 3, 2, 1, 0, 1, 1, 2, 2, 2, 2, 1, 2, 1, 0, 2, 1, 1, 1, 2, 1, 2, 1, 2, 0, 1, 1, 1, 1, 2, 3, 2, 1, 1, 0, 2, 2, 1, 2, 3, 2, 1, 1, 2, 0, 2, 1, 2, 3, 2, 1, 1, 2, 2, 0],
  parents := [0, 4, 3, 4, 6, 6, 0, 0, 0, 6, 1, 3, 4, 1, 1, 4, 4, 4, 6, 4, 2, 2, 3, 3, 4, 4, 4, 6, 4, 3, 3, 3, 3, 4, 4, 4, 6, 4, 3, 4, 4, 1, 4, 4, 4, 6, 5, 3, 5, 1, 5, 5, 5, 5, 6, 4, 3, 4, 6, 6, 6, 0, 0, 7, 4, 3, 4, 7, 7, 0, 7, 0, 8, 4, 3, 4, 8, 8, 0, 0, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0362_valid : lpqSparseCertificateCheck lpqK7Order9Cert0362 = true := by
  decide +kernel

theorem lpqK7Order9Cert0362_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0362 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0362_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0362.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0362 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0362 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0362 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0362 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0362 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0362 lpqK7Order9Cert0362_semantic_valid) s

theorem lpqK7Order9Cert0362_real_primal_bound (x : Fin lpqK7Order9Cert0362.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0362 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0362 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0362 lpqK7Order9Cert0362_valid x h

def lpqK7Order9Cert0363 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 984,
  edges := [(0, 3), (1, 2), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 1, 2, 2, 3, 3, 3, 3, 0, 1, 2, 3, 3, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 2, 1, 2, 1, 1, 0, 2, 2, 3, 2, 1, 2, 1, 1, 2, 0, 2, 3, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 2, 3, 0, 3, 3, 2, 2, 2, 3, 1, 1, 2, 3, 3, 2, 2, 2, 3, 2, 2, 2, 3, 3, 2, 2, 2, 3, 2, 3, 3, 3, 3, 2, 2, 2, 3, 2, 3, 4, 4, 3, 4, 4, 4, 3, 2, 3, 5, 3, 5, 5, 5, 5, 3, 2, 6, 2, 6, 6, 6, 2, 2, 3, 2, 7, 2, 7, 7, 2, 7, 2, 3, 2, 8, 2, 8, 8, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0363_valid : lpqSparseCertificateCheck lpqK7Order9Cert0363 = true := by
  decide +kernel

theorem lpqK7Order9Cert0363_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0363 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0363_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0363.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0363 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0363 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0363 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0363 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0363 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0363 lpqK7Order9Cert0363_semantic_valid) s

theorem lpqK7Order9Cert0363_real_primal_bound (x : Fin lpqK7Order9Cert0363.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0363 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0363 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0363 lpqK7Order9Cert0363_valid x h

def lpqK7Order9Cert0364 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 988,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 2, 1, 3, 3, 3, 0, 2, 3, 1, 1, 2, 2, 2, 3, 2, 0, 1, 3, 1, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 1, 2, 1, 3, 2, 0, 2, 1, 1, 1, 2, 1, 1, 2, 2, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 0, 2, 2, 3, 2, 2, 1, 1, 1, 2, 0, 2, 3, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 4, 3, 6, 6, 6, 0, 3, 3, 6, 1, 5, 6, 1, 1, 4, 4, 4, 6, 5, 2, 2, 6, 2, 3, 3, 3, 6, 5, 3, 3, 6, 2, 3, 3, 3, 6, 4, 5, 6, 4, 1, 4, 4, 4, 6, 5, 5, 2, 1, 5, 5, 5, 5, 6, 4, 3, 6, 6, 6, 6, 3, 3, 6, 4, 3, 7, 7, 7, 3, 7, 3, 6, 4, 3, 8, 8, 8, 3, 3, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0364_valid : lpqSparseCertificateCheck lpqK7Order9Cert0364 = true := by
  decide +kernel

theorem lpqK7Order9Cert0364_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0364 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0364_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0364.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0364 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0364 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0364 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0364 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0364 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0364 lpqK7Order9Cert0364_semantic_valid) s

theorem lpqK7Order9Cert0364_real_primal_bound (x : Fin lpqK7Order9Cert0364.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0364 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0364 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0364 lpqK7Order9Cert0364_valid x h

def lpqK7Order9Cert0365 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 991,
  edges := [(0, 4), (0, 5), (1, 3), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 1, 1, 2, 2, 2, 3, 0, 2, 1, 2, 2, 3, 3, 3, 3, 2, 0, 1, 2, 2, 1, 1, 1, 2, 1, 1, 0, 1, 1, 2, 2, 2, 1, 2, 2, 1, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1, 1, 2, 3, 1, 2, 1, 1, 0, 2, 2, 2, 3, 1, 2, 1, 1, 2, 0, 2, 2, 3, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 3, 3, 4, 0, 0, 4, 4, 4, 4, 1, 3, 1, 3, 3, 2, 2, 2, 4, 3, 2, 2, 3, 3, 2, 2, 2, 4, 3, 3, 3, 3, 3, 2, 2, 2, 4, 3, 3, 4, 4, 0, 4, 4, 4, 5, 3, 3, 5, 0, 5, 5, 5, 5, 4, 3, 6, 2, 6, 6, 6, 2, 2, 4, 3, 7, 2, 7, 7, 2, 7, 2, 4, 3, 8, 2, 8, 8, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0365_valid : lpqSparseCertificateCheck lpqK7Order9Cert0365 = true := by
  decide +kernel

theorem lpqK7Order9Cert0365_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0365 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0365_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0365.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0365 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0365 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0365 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0365 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0365 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0365 lpqK7Order9Cert0365_semantic_valid) s

theorem lpqK7Order9Cert0365_real_primal_bound (x : Fin lpqK7Order9Cert0365.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0365 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0365 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0365 lpqK7Order9Cert0365_valid x h

def lpqK7Order9Cert0366 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 997,
  edges := [(0, 3), (1, 2), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 4, 1, 2, 2, 3, 3, 3, 5, 0, 1, 4, 3, 3, 2, 2, 2, 4, 1, 0, 3, 2, 2, 1, 1, 1, 1, 4, 3, 0, 1, 1, 2, 2, 2, 2, 3, 2, 1, 0, 2, 1, 1, 1, 2, 3, 2, 1, 2, 0, 1, 1, 1, 3, 2, 1, 2, 1, 1, 0, 2, 2, 3, 2, 1, 2, 1, 1, 2, 0, 2, 3, 2, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 2, 6, 0, 3, 3, 4, 4, 4, 3, 1, 1, 4, 6, 6, 2, 2, 2, 3, 2, 2, 4, 6, 6, 2, 2, 2, 3, 2, 6, 3, 3, 3, 4, 4, 4, 3, 2, 6, 4, 4, 3, 4, 4, 4, 3, 2, 6, 5, 3, 5, 5, 5, 5, 3, 2, 6, 4, 6, 6, 6, 2, 2, 3, 2, 7, 4, 7, 7, 2, 7, 2, 3, 2, 8, 4, 8, 8, 2, 2, 8],
  demands := [(0, 2), (1, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0366_valid : lpqSparseCertificateCheck lpqK7Order9Cert0366 = true := by
  decide +kernel

theorem lpqK7Order9Cert0366_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0366 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0366_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0366.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0366 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0366 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0366 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0366 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0366 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0366 lpqK7Order9Cert0366_semantic_valid) s

theorem lpqK7Order9Cert0366_real_primal_bound (x : Fin lpqK7Order9Cert0366.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0366 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0366 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0366 lpqK7Order9Cert0366_valid x h

def lpqK7Order9Cert0367 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 998,
  edges := [(0, 6), (1, 4), (1, 5), (2, 3), (2, 5), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 3, 2, 2, 4, 1, 3, 3, 3, 0, 2, 3, 1, 1, 2, 2, 2, 3, 2, 0, 1, 3, 1, 2, 2, 2, 2, 3, 1, 0, 2, 2, 1, 1, 1, 2, 1, 3, 2, 0, 2, 1, 1, 1, 4, 1, 1, 2, 2, 0, 3, 1, 1, 1, 2, 2, 1, 1, 3, 0, 2, 2, 3, 2, 2, 1, 1, 1, 2, 0, 2, 3, 2, 2, 1, 1, 1, 2, 2, 0],
  parents := [0, 4, 3, 6, 6, 2, 0, 3, 3, 6, 1, 5, 6, 1, 1, 4, 4, 4, 6, 5, 2, 2, 6, 2, 3, 3, 3, 6, 5, 3, 3, 6, 2, 3, 3, 3, 6, 4, 5, 6, 4, 1, 4, 4, 4, 6, 5, 5, 2, 1, 5, 4, 5, 5, 6, 4, 3, 6, 6, 2, 6, 3, 3, 6, 4, 3, 7, 7, 7, 3, 7, 3, 6, 4, 3, 8, 8, 8, 3, 3, 8],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0367_valid : lpqSparseCertificateCheck lpqK7Order9Cert0367 = true := by
  decide +kernel

theorem lpqK7Order9Cert0367_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0367 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0367_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0367.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0367 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0367 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0367 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0367 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0367 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0367 lpqK7Order9Cert0367_semantic_valid) s

theorem lpqK7Order9Cert0367_real_primal_bound (x : Fin lpqK7Order9Cert0367.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0367 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0367 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0367 lpqK7Order9Cert0367_valid x h

def lpqK7Order9Cert0368 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 999,
  edges := [(0, 5), (1, 5), (1, 6), (1, 7), (1, 8), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 1, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 3, 2, 1, 3, 3, 3, 2, 0, 2, 3, 2, 1, 1, 1, 1, 4, 2, 0, 1, 2, 3, 1, 1, 1, 3, 3, 1, 0, 1, 2, 2, 2, 2, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 3, 2, 1, 0, 2, 2, 2, 3, 1, 1, 2, 1, 2, 0, 2, 2, 3, 1, 1, 2, 1, 2, 2, 0, 2, 3, 1, 1, 2, 1, 2, 2, 2, 0],
  parents := [0, 5, 6, 4, 5, 0, 1, 1, 1, 5, 1, 6, 4, 5, 1, 1, 1, 1, 5, 6, 2, 2, 3, 4, 2, 2, 2, 5, 6, 3, 3, 3, 4, 2, 2, 2, 5, 5, 3, 4, 4, 4, 4, 4, 4, 5, 5, 6, 4, 5, 5, 1, 1, 1, 5, 6, 6, 2, 6, 1, 6, 1, 1, 5, 7, 7, 2, 7, 1, 1, 7, 1, 5, 8, 8, 2, 8, 1, 1, 1, 8],
  demands := [(0, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0368_valid : lpqSparseCertificateCheck lpqK7Order9Cert0368 = true := by
  decide +kernel

theorem lpqK7Order9Cert0368_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0368 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0368_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0368.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0368 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0368 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0368 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0368 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0368 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0368 lpqK7Order9Cert0368_semantic_valid) s

theorem lpqK7Order9Cert0368_real_primal_bound (x : Fin lpqK7Order9Cert0368.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0368 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0368 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0368 lpqK7Order9Cert0368_valid x h

def lpqK7Order9Cert0369 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1003,
  edges := [(0, 4), (0, 5), (1, 3), (2, 3), (2, 6), (2, 7), (2, 8), (4, 6), (4, 7), (4, 8), (5, 6), (5, 7), (5, 8)],
  sideColors := [0, 1, 1, 0, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 5, 3, 4, 1, 1, 2, 2, 2, 5, 0, 2, 1, 4, 4, 3, 3, 3, 3, 2, 0, 1, 2, 2, 1, 1, 1, 4, 1, 1, 0, 3, 3, 2, 2, 2, 1, 4, 2, 3, 0, 2, 1, 1, 1, 1, 4, 2, 3, 2, 0, 1, 1, 1, 2, 3, 1, 2, 1, 1, 0, 2, 2, 2, 3, 1, 2, 1, 1, 2, 0, 2, 2, 3, 1, 2, 1, 1, 2, 2, 0],
  parents := [0, 3, 6, 2, 0, 0, 4, 4, 4, 4, 1, 3, 1, 6, 6, 2, 2, 2, 4, 3, 2, 2, 6, 6, 2, 2, 2, 4, 3, 3, 3, 6, 6, 2, 2, 2, 4, 3, 6, 2, 4, 0, 4, 4, 4, 5, 3, 6, 2, 0, 5, 5, 5, 5, 4, 3, 6, 2, 6, 6, 6, 2, 2, 4, 3, 7, 2, 7, 7, 2, 7, 2, 4, 3, 8, 2, 8, 8, 2, 2, 8],
  demands := [(0, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0369_valid : lpqSparseCertificateCheck lpqK7Order9Cert0369 = true := by
  decide +kernel

theorem lpqK7Order9Cert0369_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0369 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0369_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0369.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0369 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0369 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0369 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0369 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0369 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0369 lpqK7Order9Cert0369_semantic_valid) s

theorem lpqK7Order9Cert0369_real_primal_bound (x : Fin lpqK7Order9Cert0369.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0369 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0369 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0369 lpqK7Order9Cert0369_valid x h

def lpqK7Order9Cert0370 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1005,
  edges := [(0, 2), (1, 2), (1, 5), (1, 6), (1, 7), (1, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 4, 4, 3, 3, 3, 3, 2, 0, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0, 3, 3, 2, 2, 2, 2, 4, 2, 3, 0, 2, 1, 1, 1, 1, 4, 2, 3, 2, 0, 1, 1, 1, 1, 3, 1, 2, 1, 1, 0, 2, 2, 2, 3, 1, 2, 1, 1, 2, 0, 2, 2, 3, 1, 2, 1, 1, 2, 2, 0, 2, 3, 1, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 2, 0, 5, 5, 1, 1, 1, 1, 2, 1, 1, 5, 5, 1, 1, 1, 1, 2, 2, 2, 5, 5, 1, 1, 1, 1, 2, 5, 1, 3, 5, 3, 3, 3, 3, 2, 5, 1, 5, 4, 4, 4, 4, 4, 2, 5, 1, 5, 5, 5, 1, 1, 1, 2, 6, 1, 6, 6, 1, 6, 1, 1, 2, 7, 1, 7, 7, 1, 1, 7, 1, 2, 8, 1, 8, 8, 1, 1, 1, 8],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [(255, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0370_valid : lpqSparseCertificateCheck lpqK7Order9Cert0370 = true := by
  decide +kernel

theorem lpqK7Order9Cert0370_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0370 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0370_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0370.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0370 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0370 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0370 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0370 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0370 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0370 lpqK7Order9Cert0370_semantic_valid) s

theorem lpqK7Order9Cert0370_real_primal_bound (x : Fin lpqK7Order9Cert0370.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0370 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0370 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0370 lpqK7Order9Cert0370_valid x h

def lpqK7Order9Cert0371 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1006,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (2, 3), (2, 4), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 3, 2, 2, 1, 1, 1, 1, 4, 0, 1, 2, 2, 3, 3, 3, 3, 3, 1, 0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 0, 2, 1, 1, 1, 1, 2, 2, 1, 2, 0, 1, 1, 1, 1, 1, 3, 2, 1, 1, 0, 2, 2, 2, 1, 3, 2, 1, 1, 2, 0, 2, 2, 1, 3, 2, 1, 1, 2, 2, 0, 2, 1, 3, 2, 1, 1, 2, 2, 2, 0],
  parents := [0, 2, 3, 5, 5, 0, 0, 0, 0, 5, 1, 1, 2, 2, 3, 3, 3, 3, 5, 2, 2, 2, 2, 3, 3, 3, 3, 5, 2, 3, 3, 2, 3, 3, 3, 3, 5, 2, 4, 2, 4, 4, 4, 4, 4, 5, 2, 3, 5, 5, 5, 0, 0, 0, 6, 2, 3, 6, 6, 0, 6, 0, 0, 7, 2, 3, 7, 7, 0, 0, 7, 0, 8, 2, 3, 8, 8, 0, 0, 0, 8],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0371_valid : lpqSparseCertificateCheck lpqK7Order9Cert0371 = true := by
  decide +kernel

theorem lpqK7Order9Cert0371_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0371 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0371_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0371.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0371 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0371 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0371 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0371 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0371 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0371 lpqK7Order9Cert0371_semantic_valid) s

theorem lpqK7Order9Cert0371_real_primal_bound (x : Fin lpqK7Order9Cert0371.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0371 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0371 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0371 lpqK7Order9Cert0371_valid x h

def lpqK7Order9Cert0372 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1008,
  edges := [(0, 1), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 1, 2, 2, 2, 3, 3, 3, 3, 1, 0, 1, 1, 1, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 1, 2, 1, 2, 0, 2, 1, 1, 1, 1, 2, 1, 2, 2, 0, 1, 1, 1, 1, 3, 2, 1, 1, 1, 0, 2, 2, 2, 3, 2, 1, 1, 1, 2, 0, 2, 2, 3, 2, 1, 1, 1, 2, 2, 0, 2, 3, 2, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 0, 1, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2, 1, 1, 2, 2, 2, 2, 1, 3, 1, 3, 1, 3, 3, 3, 3, 1, 4, 1, 1, 4, 4, 4, 4, 4, 1, 2, 5, 5, 5, 5, 2, 2, 2, 1, 2, 6, 6, 6, 2, 6, 2, 2, 1, 2, 7, 7, 7, 2, 2, 7, 2, 1, 2, 8, 8, 8, 2, 2, 2, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0372_valid : lpqSparseCertificateCheck lpqK7Order9Cert0372 = true := by
  decide +kernel

theorem lpqK7Order9Cert0372_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0372 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0372_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0372.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0372 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0372 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0372 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0372 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0372 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0372 lpqK7Order9Cert0372_semantic_valid) s

theorem lpqK7Order9Cert0372_real_primal_bound (x : Fin lpqK7Order9Cert0372.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0372 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0372 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0372 lpqK7Order9Cert0372_valid x h

def lpqK7Order9Cert0373 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1015,
  edges := [(0, 4), (1, 3), (2, 3), (2, 4), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 3, 1, 3, 3, 2, 2, 4, 0, 2, 1, 3, 5, 5, 4, 4, 2, 2, 0, 1, 1, 3, 3, 2, 2, 3, 1, 1, 0, 2, 4, 4, 3, 3, 1, 3, 1, 2, 0, 2, 2, 1, 1, 3, 5, 3, 4, 2, 0, 2, 1, 1, 3, 5, 3, 4, 2, 2, 0, 1, 1, 2, 4, 2, 3, 1, 1, 1, 0, 2, 2, 4, 2, 3, 1, 1, 1, 2, 0],
  parents := [0, 3, 4, 2, 0, 7, 7, 4, 4, 4, 1, 3, 1, 2, 7, 7, 4, 4, 4, 3, 2, 2, 2, 7, 7, 4, 4, 4, 3, 3, 3, 2, 7, 7, 4, 4, 4, 3, 4, 2, 4, 7, 7, 4, 4, 4, 3, 4, 2, 7, 5, 7, 5, 5, 4, 3, 4, 2, 7, 7, 6, 6, 6, 4, 3, 4, 2, 7, 7, 7, 7, 4, 4, 3, 4, 2, 8, 8, 8, 4, 8],
  demands := [(0, 1), (1, 7), (1, 8), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(5, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0373_valid : lpqSparseCertificateCheck lpqK7Order9Cert0373 = true := by
  decide +kernel

theorem lpqK7Order9Cert0373_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0373 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0373_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0373.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0373 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0373 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0373 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0373 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0373 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0373 lpqK7Order9Cert0373_semantic_valid) s

theorem lpqK7Order9Cert0373_real_primal_bound (x : Fin lpqK7Order9Cert0373.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0373 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0373 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0373 lpqK7Order9Cert0373_valid x h

def lpqK7Order9Cert0374 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1017,
  edges := [(0, 7), (0, 8), (1, 5), (1, 6), (2, 4), (3, 4), (3, 7), (3, 8), (4, 5), (4, 6)],
  sideColors := [0, 1, 0, 0, 1, 0, 0, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 4, 2, 3, 4, 4, 1, 1, 5, 0, 3, 3, 2, 1, 1, 4, 4, 4, 3, 0, 2, 1, 2, 2, 3, 3, 2, 3, 2, 0, 1, 2, 2, 1, 1, 3, 2, 1, 1, 0, 1, 1, 2, 2, 4, 1, 2, 2, 1, 0, 2, 3, 3, 4, 1, 2, 2, 1, 2, 0, 3, 3, 1, 4, 3, 1, 2, 3, 3, 0, 2, 1, 4, 3, 1, 2, 3, 3, 2, 0],
  parents := [0, 5, 4, 7, 3, 4, 4, 0, 0, 7, 1, 4, 4, 5, 1, 1, 3, 3, 7, 5, 2, 4, 2, 4, 4, 3, 3, 7, 5, 4, 3, 3, 4, 4, 3, 3, 7, 5, 4, 4, 4, 4, 4, 3, 3, 7, 5, 4, 4, 5, 5, 1, 3, 3, 7, 6, 4, 4, 6, 1, 6, 3, 3, 7, 5, 4, 7, 3, 4, 4, 7, 0, 8, 5, 4, 8, 3, 4, 4, 0, 8],
  demands := [(0, 2), (0, 5), (0, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(59, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0374_valid : lpqSparseCertificateCheck lpqK7Order9Cert0374 = true := by
  decide +kernel

theorem lpqK7Order9Cert0374_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0374 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0374_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0374.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0374 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0374 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0374 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0374 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0374 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0374 lpqK7Order9Cert0374_semantic_valid) s

theorem lpqK7Order9Cert0374_real_primal_bound (x : Fin lpqK7Order9Cert0374.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0374 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0374 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0374 lpqK7Order9Cert0374_valid x h

def lpqK7Order9Cert0375 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1018,
  edges := [(0, 7), (0, 8), (1, 2), (2, 5), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 1, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 3, 2, 4, 4, 3, 3, 1, 1, 3, 0, 1, 3, 3, 2, 2, 2, 2, 2, 1, 0, 2, 2, 1, 1, 1, 1, 4, 3, 2, 0, 2, 1, 1, 3, 3, 4, 3, 2, 2, 0, 1, 1, 3, 3, 3, 2, 1, 1, 1, 0, 2, 2, 2, 3, 2, 1, 1, 1, 2, 0, 2, 2, 1, 2, 1, 3, 3, 2, 2, 0, 2, 1, 2, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 2, 7, 5, 5, 2, 2, 0, 0, 7, 1, 1, 5, 5, 2, 2, 2, 2, 7, 2, 2, 5, 5, 2, 2, 2, 2, 7, 2, 5, 3, 5, 3, 3, 2, 2, 7, 2, 5, 5, 4, 4, 4, 2, 2, 7, 2, 5, 5, 5, 5, 2, 2, 2, 7, 2, 6, 6, 6, 2, 6, 2, 2, 7, 2, 7, 5, 5, 2, 2, 7, 0, 8, 2, 8, 5, 5, 2, 2, 0, 8],
  demands := [(0, 3), (0, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0375_valid : lpqSparseCertificateCheck lpqK7Order9Cert0375 = true := by
  decide +kernel

theorem lpqK7Order9Cert0375_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0375 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0375_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0375.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0375 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0375 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0375 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0375 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0375 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0375 lpqK7Order9Cert0375_semantic_valid) s

theorem lpqK7Order9Cert0375_real_primal_bound (x : Fin lpqK7Order9Cert0375.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0375 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0375 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0375 lpqK7Order9Cert0375_valid x h

def lpqK7Order9Cert0376 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1020,
  edges := [(0, 7), (0, 8), (1, 4), (2, 4), (2, 7), (2, 8), (3, 4), (3, 5), (3, 6)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 3, 5, 5, 1, 1, 4, 0, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 4, 2, 2, 0, 1, 1, 1, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 2, 5, 3, 3, 1, 2, 0, 2, 4, 4, 5, 3, 3, 1, 2, 2, 0, 4, 4, 1, 3, 1, 3, 2, 4, 4, 0, 2, 1, 3, 1, 3, 2, 4, 4, 2, 0],
  parents := [0, 4, 7, 4, 2, 3, 3, 0, 0, 7, 1, 4, 4, 1, 3, 3, 2, 2, 7, 4, 2, 4, 2, 3, 3, 2, 2, 7, 4, 4, 3, 3, 3, 3, 2, 2, 7, 4, 4, 4, 4, 3, 3, 2, 2, 7, 4, 4, 5, 3, 5, 3, 2, 2, 7, 4, 4, 6, 3, 3, 6, 2, 2, 7, 4, 7, 4, 2, 3, 3, 7, 0, 8, 4, 8, 4, 2, 3, 3, 0, 8],
  demands := [(0, 1), (0, 3), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(61, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0376_valid : lpqSparseCertificateCheck lpqK7Order9Cert0376 = true := by
  decide +kernel

theorem lpqK7Order9Cert0376_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0376 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0376_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0376.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0376 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0376 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0376 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0376 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0376 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0376 lpqK7Order9Cert0376_semantic_valid) s

theorem lpqK7Order9Cert0376_real_primal_bound (x : Fin lpqK7Order9Cert0376.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0376 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0376 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0376 lpqK7Order9Cert0376_valid x h

def lpqK7Order9Cert0377 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1021,
  edges := [(0, 2), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 1, 3, 3, 3, 3, 2, 2, 2, 0, 1, 3, 3, 1, 1, 2, 2, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 4, 1, 1, 3, 1, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 0, 3, 3, 2, 2, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 2, 0, 7, 7, 1, 1, 2, 2, 2, 1, 1, 7, 7, 1, 1, 2, 2, 2, 2, 2, 7, 7, 1, 1, 2, 2, 2, 2, 7, 3, 7, 1, 1, 3, 3, 2, 2, 7, 7, 4, 1, 1, 4, 4, 2, 5, 1, 7, 7, 5, 1, 2, 2, 2, 6, 1, 7, 7, 1, 6, 2, 2, 2, 2, 7, 7, 7, 1, 1, 7, 2, 2, 2, 8, 8, 8, 1, 1, 2, 8],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0377_valid : lpqSparseCertificateCheck lpqK7Order9Cert0377 = true := by
  decide +kernel

theorem lpqK7Order9Cert0377_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0377 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0377_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0377.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0377 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0377 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0377 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0377 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0377 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0377 lpqK7Order9Cert0377_semantic_valid) s

theorem lpqK7Order9Cert0377_real_primal_bound (x : Fin lpqK7Order9Cert0377.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0377 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0377 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0377 lpqK7Order9Cert0377_valid x h

def lpqK7Order9Cert0378 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1023,
  edges := [(0, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 3, 3, 2, 2, 2, 2, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 3, 3, 1, 1, 2, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 5, 0, 7, 7, 2, 2, 2, 2, 2, 1, 5, 7, 7, 1, 1, 1, 1, 2, 5, 2, 7, 7, 2, 2, 2, 2, 2, 7, 7, 3, 7, 1, 1, 3, 3, 2, 7, 7, 7, 4, 1, 1, 4, 4, 2, 5, 5, 7, 7, 5, 1, 1, 1, 2, 6, 6, 7, 7, 1, 6, 1, 1, 2, 7, 7, 7, 7, 1, 1, 7, 1, 2, 8, 8, 8, 8, 1, 1, 1, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0378_valid : lpqSparseCertificateCheck lpqK7Order9Cert0378 = true := by
  decide +kernel

theorem lpqK7Order9Cert0378_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0378 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0378_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0378.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0378 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0378 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0378 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0378 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0378 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0378 lpqK7Order9Cert0378_semantic_valid) s

theorem lpqK7Order9Cert0378_real_primal_bound (x : Fin lpqK7Order9Cert0378.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0378 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0378 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0378 lpqK7Order9Cert0378_valid x h

def lpqK7Order9Cert0379 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1027,
  edges := [(0, 2), (0, 7), (0, 8), (1, 2), (1, 5), (1, 6), (3, 7), (3, 8), (4, 7), (4, 8)],
  sideColors := [0, 0, 1, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 1, 2, 2, 3, 3, 1, 1, 2, 0, 1, 4, 4, 1, 1, 3, 3, 1, 1, 0, 3, 3, 2, 2, 2, 2, 2, 4, 3, 0, 2, 5, 5, 1, 1, 2, 4, 3, 2, 0, 5, 5, 1, 1, 3, 1, 2, 5, 5, 0, 2, 4, 4, 3, 1, 2, 5, 5, 2, 0, 4, 4, 1, 3, 2, 1, 1, 4, 4, 0, 2, 1, 3, 2, 1, 1, 4, 4, 2, 0],
  parents := [0, 2, 0, 7, 7, 1, 1, 0, 0, 2, 1, 1, 7, 7, 1, 1, 0, 0, 2, 2, 2, 7, 7, 1, 1, 0, 0, 7, 2, 0, 3, 7, 1, 1, 3, 3, 7, 2, 0, 7, 4, 1, 1, 4, 4, 2, 5, 1, 7, 7, 5, 1, 0, 0, 2, 6, 1, 7, 7, 1, 6, 0, 0, 7, 2, 0, 7, 7, 1, 1, 7, 0, 8, 2, 0, 8, 8, 1, 1, 0, 8],
  demands := [(1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(49, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0379_valid : lpqSparseCertificateCheck lpqK7Order9Cert0379 = true := by
  decide +kernel

theorem lpqK7Order9Cert0379_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0379 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0379_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0379.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0379 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0379 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0379 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0379 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0379 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0379 lpqK7Order9Cert0379_semantic_valid) s

theorem lpqK7Order9Cert0379_real_primal_bound (x : Fin lpqK7Order9Cert0379.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0379 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0379 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0379 lpqK7Order9Cert0379_valid x h

def lpqK7Order9Cert0380 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1028,
  edges := [(0, 2), (1, 5), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 5), (3, 6), (4, 5), (4, 6)],
  sideColors := [0, 1, 1, 1, 1, 0, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 3, 1, 5, 5, 4, 4, 2, 2, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 4, 4, 3, 3, 1, 1, 5, 2, 4, 0, 2, 1, 1, 3, 3, 5, 2, 4, 2, 0, 1, 1, 3, 3, 4, 1, 3, 1, 1, 0, 2, 2, 2, 4, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 7, 0, 5, 5, 1, 1, 2, 2, 2, 1, 7, 5, 5, 1, 1, 1, 1, 2, 7, 2, 5, 5, 1, 1, 2, 2, 2, 5, 7, 3, 5, 3, 3, 1, 1, 2, 5, 7, 5, 4, 4, 4, 1, 1, 2, 5, 7, 5, 5, 5, 1, 1, 1, 2, 6, 7, 6, 6, 1, 6, 1, 1, 2, 7, 7, 5, 5, 1, 1, 7, 1, 2, 8, 8, 5, 5, 1, 1, 1, 8],
  demands := [(0, 5), (0, 6), (2, 3), (2, 4)],
  weights := [25, 25, 25, 25],
  dualCuts := [(60, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0380_valid : lpqSparseCertificateCheck lpqK7Order9Cert0380 = true := by
  decide +kernel

theorem lpqK7Order9Cert0380_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0380 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0380_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0380.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0380 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0380 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0380 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0380 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0380 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0380 lpqK7Order9Cert0380_semantic_valid) s

theorem lpqK7Order9Cert0380_real_primal_bound (x : Fin lpqK7Order9Cert0380.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0380 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0380 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0380 lpqK7Order9Cert0380_valid x h

def lpqK7Order9Cert0381 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1030,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (2, 3), (2, 6), (2, 7), (2, 8), (3, 4), (3, 5)],
  sideColors := [0, 1, 0, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 5, 2, 3, 4, 4, 1, 1, 1, 5, 0, 3, 2, 1, 1, 4, 4, 4, 2, 3, 0, 1, 2, 2, 1, 1, 1, 3, 2, 1, 0, 1, 1, 2, 2, 2, 4, 1, 2, 1, 0, 2, 3, 3, 3, 4, 1, 2, 1, 2, 0, 3, 3, 3, 1, 4, 1, 2, 3, 3, 0, 2, 2, 1, 4, 1, 2, 3, 3, 2, 0, 2, 1, 4, 1, 2, 3, 3, 2, 2, 0],
  parents := [0, 4, 6, 2, 3, 3, 0, 0, 0, 6, 1, 3, 4, 1, 1, 2, 2, 2, 6, 4, 2, 2, 3, 3, 2, 2, 2, 6, 4, 3, 3, 3, 3, 2, 2, 2, 6, 4, 3, 4, 4, 1, 2, 2, 2, 6, 5, 3, 5, 1, 5, 2, 2, 2, 6, 4, 6, 2, 3, 3, 6, 0, 0, 7, 4, 7, 2, 3, 3, 0, 7, 0, 8, 4, 8, 2, 3, 3, 0, 0, 8],
  demands := [(0, 4), (0, 5), (1, 6), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(29, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0381_valid : lpqSparseCertificateCheck lpqK7Order9Cert0381 = true := by
  decide +kernel

theorem lpqK7Order9Cert0381_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0381 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0381_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0381.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0381 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0381 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0381 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0381 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0381 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0381 lpqK7Order9Cert0381_semantic_valid) s

theorem lpqK7Order9Cert0381_real_primal_bound (x : Fin lpqK7Order9Cert0381.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0381 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0381 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0381 lpqK7Order9Cert0381_valid x h

def lpqK7Order9Cert0382 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1031,
  edges := [(0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 3, 3, 3, 4, 2, 2, 0, 1, 1, 3, 3, 3, 3, 1, 1, 1, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 4, 4, 1, 1, 0, 0, 0, 6, 1, 4, 4, 1, 1, 1, 1, 1, 6, 4, 2, 4, 2, 2, 1, 1, 1, 6, 4, 4, 3, 3, 3, 1, 1, 1, 6, 4, 4, 4, 4, 1, 1, 1, 1, 6, 5, 5, 5, 1, 5, 1, 1, 1, 6, 6, 4, 4, 1, 1, 6, 0, 0, 7, 7, 4, 4, 1, 1, 0, 7, 0, 8, 8, 4, 4, 1, 1, 0, 0, 8],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0382_valid : lpqSparseCertificateCheck lpqK7Order9Cert0382 = true := by
  decide +kernel

theorem lpqK7Order9Cert0382_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0382 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0382_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0382.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0382 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0382 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0382 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0382 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0382 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0382 lpqK7Order9Cert0382_semantic_valid) s

theorem lpqK7Order9Cert0382_real_primal_bound (x : Fin lpqK7Order9Cert0382.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0382 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0382 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0382 lpqK7Order9Cert0382_valid x h

def lpqK7Order9Cert0383 : LPQSparseCertificate := {
  vertexCount := 9,
  sourceIndex := 1032,
  edges := [(0, 3), (0, 6), (0, 7), (0, 8), (1, 2), (1, 6), (1, 7), (1, 8), (2, 4), (2, 5), (3, 4), (3, 5)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 1, 2, 2, 1, 1, 1, 2, 0, 1, 3, 2, 2, 1, 1, 1, 3, 1, 0, 2, 1, 1, 2, 2, 2, 1, 3, 2, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1, 0, 2, 3, 3, 3, 2, 2, 1, 1, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 0, 2, 2, 1, 1, 2, 2, 3, 3, 2, 0, 2, 1, 1, 2, 2, 3, 3, 2, 2, 0],
  parents := [0, 6, 4, 0, 3, 3, 0, 0, 0, 6, 1, 1, 4, 2, 2, 1, 1, 1, 6, 2, 2, 4, 2, 2, 1, 1, 1, 3, 6, 4, 3, 3, 3, 0, 0, 0, 3, 2, 4, 4, 4, 2, 1, 1, 1, 3, 2, 5, 5, 2, 5, 1, 1, 1, 6, 6, 1, 0, 3, 3, 6, 0, 0, 7, 7, 1, 0, 3, 3, 0, 7, 0, 8, 8, 1, 0, 3, 3, 0, 0, 8],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqK7Order9Cert0383_valid : lpqSparseCertificateCheck lpqK7Order9Cert0383 = true := by
  decide +kernel

theorem lpqK7Order9Cert0383_semantic_valid : lpqSparseGraphSemanticCheck lpqK7Order9Cert0383 = true := by
  classical
  decide +kernel

theorem lpqK7Order9Cert0383_distances_are_shortest :
    ∀ s : Fin lpqK7Order9Cert0383.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0383 u.val v.val) s k t →
        lpqSparseDistanceAt lpqK7Order9Cert0383 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqK7Order9Cert0383 u.val v.val) s
        (lpqSparseDistanceAt lpqK7Order9Cert0383 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqK7Order9Cert0383 (lpqSparseGraphSemanticCheck_sound lpqK7Order9Cert0383 lpqK7Order9Cert0383_semantic_valid) s

theorem lpqK7Order9Cert0383_real_primal_bound (x : Fin lpqK7Order9Cert0383.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqK7Order9Cert0383 x) :
    lpqSparsePrimalObjective lpqK7Order9Cert0383 x ≤ (9 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqK7Order9Cert0383 lpqK7Order9Cert0383_valid x h

end Erdos23
