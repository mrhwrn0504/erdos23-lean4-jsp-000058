module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0336 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 906,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 4, 4, 1, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 9, 9, 0, 0, 0, 7, 1, 7, 7, 7, 9, 9, 1, 1, 1, 7, 7, 2, 7, 7, 9, 9, 2, 2, 2, 7, 7, 7, 3, 7, 9, 9, 3, 3, 3, 7, 7, 7, 7, 4, 9, 9, 4, 4, 0, 9, 9, 9, 9, 7, 5, 9, 0, 0, 5, 9, 9, 9, 9, 7, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 7, 9, 9, 0, 0, 9],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0336_valid : lpqSparseCertificateCheck lpqOrder10Cert0336 = true := by
  decide +kernel

theorem lpqOrder10Cert0336_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0336 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0336_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0336.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0336 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0336 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0336 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0336 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0336 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0336 lpqOrder10Cert0336_semantic_valid) s

theorem lpqOrder10Cert0336_real_primal_bound (x : Fin lpqOrder10Cert0336.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0336 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0336 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0336 lpqOrder10Cert0336_valid x h

def lpqOrder10Cert0337 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 907,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 9, 9, 0, 0, 0, 7, 1, 7, 7, 7, 9, 9, 1, 1, 1, 7, 7, 2, 7, 7, 9, 9, 2, 2, 2, 7, 7, 7, 3, 7, 9, 9, 3, 3, 3, 7, 7, 7, 7, 4, 9, 9, 4, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0337_valid : lpqSparseCertificateCheck lpqOrder10Cert0337 = true := by
  decide +kernel

theorem lpqOrder10Cert0337_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0337 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0337_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0337.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0337 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0337 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0337 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0337 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0337 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0337 lpqOrder10Cert0337_semantic_valid) s

theorem lpqOrder10Cert0337_real_primal_bound (x : Fin lpqOrder10Cert0337.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0337 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0337 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0337 lpqOrder10Cert0337_valid x h

def lpqOrder10Cert0338 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 911,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 4, 4, 1, 3, 3, 2, 2, 2, 2, 4, 0, 4, 3, 1, 3, 2, 2, 2, 2, 4, 4, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 3, 2, 0, 2, 1, 1, 1, 1, 3, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 3, 7, 7, 7, 7, 4, 8, 9, 4, 0, 0, 8, 8, 8, 8, 7, 5, 9, 0, 5, 0, 9, 9, 9, 9, 7, 8, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 7, 8, 9, 0, 8, 0, 9, 9, 9, 9, 7, 8, 9, 0, 0, 9],
  demands := [(4, 5), (4, 6), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0338_valid : lpqSparseCertificateCheck lpqOrder10Cert0338 = true := by
  decide +kernel

theorem lpqOrder10Cert0338_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0338 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0338_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0338.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0338 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0338 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0338 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0338 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0338 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0338 lpqOrder10Cert0338_semantic_valid) s

theorem lpqOrder10Cert0338_real_primal_bound (x : Fin lpqOrder10Cert0338.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0338 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0338 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0338 lpqOrder10Cert0338_valid x h

def lpqOrder10Cert0339 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 912,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 4, 2, 1, 3, 1, 2, 2, 2, 2, 4, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 3, 7, 7, 7, 7, 4, 8, 9, 4, 0, 4, 8, 8, 8, 8, 7, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 7, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(4, 5), (5, 6)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0339_valid : lpqSparseCertificateCheck lpqOrder10Cert0339 = true := by
  decide +kernel

theorem lpqOrder10Cert0339_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0339 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0339_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0339.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0339 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0339 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0339 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0339 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0339 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0339 lpqOrder10Cert0339_semantic_valid) s

theorem lpqOrder10Cert0339_real_primal_bound (x : Fin lpqOrder10Cert0339.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0339 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0339 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0339 lpqOrder10Cert0339_valid x h

def lpqOrder10Cert0340 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 913,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 0, 7, 7, 7, 7, 4, 9, 9, 4, 0, 4, 8, 8, 8, 8, 9, 5, 9, 0, 5, 5, 9, 9, 9, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 7, 8, 9, 0, 8, 0, 9, 9, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [(3, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0340_valid : lpqSparseCertificateCheck lpqOrder10Cert0340 = true := by
  decide +kernel

theorem lpqOrder10Cert0340_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0340 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0340_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0340.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0340 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0340 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0340 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0340 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0340 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0340 lpqOrder10Cert0340_semantic_valid) s

theorem lpqOrder10Cert0340_real_primal_bound (x : Fin lpqOrder10Cert0340.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0340 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0340 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0340 lpqOrder10Cert0340_valid x h

def lpqOrder10Cert0341 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 914,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 3, 7, 7, 7, 7, 4, 9, 9, 4, 0, 4, 8, 8, 8, 8, 9, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 7, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0341_valid : lpqSparseCertificateCheck lpqOrder10Cert0341 = true := by
  decide +kernel

theorem lpqOrder10Cert0341_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0341 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0341_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0341.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0341 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0341 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0341 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0341 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0341 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0341 lpqOrder10Cert0341_semantic_valid) s

theorem lpqOrder10Cert0341_real_primal_bound (x : Fin lpqOrder10Cert0341.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0341 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0341 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0341 lpqOrder10Cert0341_valid x h

def lpqOrder10Cert0342 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 916,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 3, 7, 7, 7, 7, 4, 8, 9, 4, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0342_valid : lpqSparseCertificateCheck lpqOrder10Cert0342 = true := by
  decide +kernel

theorem lpqOrder10Cert0342_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0342 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0342_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0342.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0342 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0342 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0342 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0342 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0342 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0342 lpqOrder10Cert0342_semantic_valid) s

theorem lpqOrder10Cert0342_real_primal_bound (x : Fin lpqOrder10Cert0342.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0342 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0342 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0342 lpqOrder10Cert0342_valid x h

def lpqOrder10Cert0343 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 917,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 3, 7, 7, 7, 7, 4, 8, 9, 4, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0343_valid : lpqSparseCertificateCheck lpqOrder10Cert0343 = true := by
  decide +kernel

theorem lpqOrder10Cert0343_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0343 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0343_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0343.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0343 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0343 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0343 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0343 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0343 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0343 lpqOrder10Cert0343_semantic_valid) s

theorem lpqOrder10Cert0343_real_primal_bound (x : Fin lpqOrder10Cert0343.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0343 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0343 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0343 lpqOrder10Cert0343_valid x h

def lpqOrder10Cert0344 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 918,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 4, 4, 1, 1, 3, 2, 2, 2, 2, 0, 4, 4, 1, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 9, 9, 0, 0, 0, 7, 1, 7, 7, 7, 9, 9, 1, 1, 1, 7, 7, 2, 7, 7, 9, 9, 2, 2, 2, 7, 7, 7, 3, 7, 9, 9, 3, 3, 0, 7, 7, 7, 7, 4, 9, 9, 4, 4, 0, 9, 9, 9, 7, 7, 5, 9, 0, 0, 5, 9, 9, 9, 7, 7, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 7, 7, 9, 9, 0, 0, 9],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0344_valid : lpqSparseCertificateCheck lpqOrder10Cert0344 = true := by
  decide +kernel

theorem lpqOrder10Cert0344_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0344 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0344_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0344.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0344 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0344 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0344 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0344 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0344 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0344 lpqOrder10Cert0344_semantic_valid) s

theorem lpqOrder10Cert0344_real_primal_bound (x : Fin lpqOrder10Cert0344.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0344 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0344 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0344 lpqOrder10Cert0344_valid x h

def lpqOrder10Cert0345 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 919,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 4, 1, 1, 3, 2, 2, 2, 2, 0, 4, 2, 1, 3, 1, 2, 2, 2, 2, 4, 0, 4, 3, 1, 3, 2, 2, 2, 4, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 3, 2, 0, 2, 1, 1, 1, 3, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 0, 7, 7, 7, 7, 4, 8, 9, 4, 0, 4, 8, 8, 8, 8, 7, 5, 9, 0, 5, 0, 9, 9, 9, 7, 9, 8, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 7, 8, 9, 0, 8, 0, 9, 9, 9, 7, 9, 8, 9, 0, 0, 9],
  demands := [(3, 6), (4, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0345_valid : lpqSparseCertificateCheck lpqOrder10Cert0345 = true := by
  decide +kernel

theorem lpqOrder10Cert0345_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0345 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0345_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0345.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0345 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0345 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0345 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0345 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0345 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0345 lpqOrder10Cert0345_semantic_valid) s

theorem lpqOrder10Cert0345_real_primal_bound (x : Fin lpqOrder10Cert0345.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0345 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0345 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0345 lpqOrder10Cert0345_valid x h

def lpqOrder10Cert0346 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 920,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 0, 7, 7, 7, 3, 7, 8, 9, 3, 3, 0, 7, 7, 7, 7, 4, 9, 9, 4, 0, 4, 8, 8, 8, 8, 9, 5, 9, 0, 5, 5, 9, 9, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 7, 8, 9, 0, 8, 0, 9, 9, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(2, 6), (3, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0346_valid : lpqSparseCertificateCheck lpqOrder10Cert0346 = true := by
  decide +kernel

theorem lpqOrder10Cert0346_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0346 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0346_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0346.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0346 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0346 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0346 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0346 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0346 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0346 lpqOrder10Cert0346_semantic_valid) s

theorem lpqOrder10Cert0346_real_primal_bound (x : Fin lpqOrder10Cert0346.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0346 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0346 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0346 lpqOrder10Cert0346_valid x h

def lpqOrder10Cert0347 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 921,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 4, 1, 1, 3, 2, 2, 2, 2, 0, 2, 4, 1, 1, 3, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 0, 7, 7, 7, 7, 4, 8, 9, 4, 4, 0, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 7, 7, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 7, 7, 9, 9, 0, 0, 9],
  demands := [(3, 6), (4, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0347_valid : lpqSparseCertificateCheck lpqOrder10Cert0347 = true := by
  decide +kernel

theorem lpqOrder10Cert0347_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0347 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0347_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0347.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0347 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0347 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0347 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0347 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0347 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0347 lpqOrder10Cert0347_semantic_valid) s

theorem lpqOrder10Cert0347_real_primal_bound (x : Fin lpqOrder10Cert0347.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0347 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0347 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0347 lpqOrder10Cert0347_valid x h

def lpqOrder10Cert0348 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 922,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 8, 0, 0, 0, 7, 1, 7, 7, 7, 8, 8, 1, 1, 0, 7, 7, 2, 7, 7, 8, 8, 2, 2, 0, 7, 7, 7, 3, 7, 9, 9, 3, 0, 3, 7, 7, 7, 7, 4, 9, 9, 4, 0, 4, 8, 8, 8, 9, 9, 5, 8, 0, 5, 5, 8, 8, 8, 9, 9, 8, 6, 0, 6, 6, 7, 7, 7, 7, 7, 8, 8, 7, 0, 0, 8, 8, 8, 7, 7, 8, 8, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0348_valid : lpqSparseCertificateCheck lpqOrder10Cert0348 = true := by
  decide +kernel

theorem lpqOrder10Cert0348_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0348 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0348_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0348.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0348 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0348 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0348 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0348 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0348 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0348 lpqOrder10Cert0348_semantic_valid) s

theorem lpqOrder10Cert0348_real_primal_bound (x : Fin lpqOrder10Cert0348.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0348 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0348 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0348 lpqOrder10Cert0348_valid x h

def lpqOrder10Cert0349 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 923,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 8, 0, 0, 0, 7, 1, 7, 7, 7, 8, 8, 1, 1, 1, 7, 7, 2, 7, 7, 8, 8, 2, 2, 0, 7, 7, 7, 3, 7, 9, 9, 3, 0, 3, 7, 7, 7, 7, 4, 9, 9, 4, 0, 4, 8, 8, 8, 9, 9, 5, 8, 0, 5, 5, 8, 8, 8, 9, 9, 8, 6, 0, 6, 6, 7, 7, 7, 7, 7, 8, 8, 7, 0, 0, 8, 8, 8, 7, 7, 8, 8, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0349_valid : lpqSparseCertificateCheck lpqOrder10Cert0349 = true := by
  decide +kernel

theorem lpqOrder10Cert0349_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0349 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0349_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0349.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0349 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0349 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0349 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0349 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0349 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0349 lpqOrder10Cert0349_semantic_valid) s

theorem lpqOrder10Cert0349_real_primal_bound (x : Fin lpqOrder10Cert0349.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0349 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0349 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0349 lpqOrder10Cert0349_valid x h

def lpqOrder10Cert0350 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 924,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 3, 1, 2, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 3, 3, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 8, 0, 0, 0, 7, 1, 7, 7, 7, 8, 8, 1, 1, 1, 7, 7, 2, 7, 7, 8, 8, 2, 2, 2, 7, 7, 7, 3, 7, 9, 9, 3, 0, 3, 7, 7, 7, 7, 4, 9, 9, 4, 0, 4, 8, 8, 8, 9, 9, 5, 8, 0, 5, 5, 8, 8, 8, 9, 9, 8, 6, 0, 6, 6, 7, 7, 7, 7, 7, 8, 8, 7, 0, 0, 8, 8, 8, 7, 7, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0350_valid : lpqSparseCertificateCheck lpqOrder10Cert0350 = true := by
  decide +kernel

theorem lpqOrder10Cert0350_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0350 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0350_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0350.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0350 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0350 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0350 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0350 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0350 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0350 lpqOrder10Cert0350_semantic_valid) s

theorem lpqOrder10Cert0350_real_primal_bound (x : Fin lpqOrder10Cert0350.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0350 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0350 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0350 lpqOrder10Cert0350_valid x h

def lpqOrder10Cert0351 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 925,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 4, 1, 1, 3, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 9, 0, 0, 0, 7, 1, 7, 7, 7, 8, 9, 1, 1, 1, 7, 7, 2, 7, 7, 8, 9, 2, 2, 2, 7, 7, 7, 3, 7, 8, 9, 3, 3, 3, 7, 7, 7, 7, 4, 8, 9, 4, 4, 0, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 7, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 7, 9, 9, 0, 0, 9],
  demands := [(4, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0351_valid : lpqSparseCertificateCheck lpqOrder10Cert0351 = true := by
  decide +kernel

theorem lpqOrder10Cert0351_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0351 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0351_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0351.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0351 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0351 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0351 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0351 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0351 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0351 lpqOrder10Cert0351_semantic_valid) s

theorem lpqOrder10Cert0351_real_primal_bound (x : Fin lpqOrder10Cert0351.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0351 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0351 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0351 lpqOrder10Cert0351_valid x h

def lpqOrder10Cert0352 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 926,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 4, 4, 1, 3, 3, 2, 2, 2, 2, 4, 0, 2, 3, 1, 1, 2, 2, 2, 2, 4, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 1, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 8, 0, 0, 0, 7, 1, 7, 7, 7, 8, 8, 1, 1, 1, 7, 7, 2, 7, 7, 8, 8, 2, 2, 2, 7, 7, 7, 3, 7, 8, 8, 3, 3, 3, 7, 7, 7, 7, 4, 8, 8, 4, 0, 0, 8, 8, 8, 8, 7, 5, 8, 0, 5, 5, 8, 8, 8, 8, 7, 8, 6, 0, 6, 6, 7, 7, 7, 7, 7, 8, 8, 7, 0, 0, 8, 8, 8, 8, 7, 8, 8, 0, 8, 0, 9, 9, 9, 9, 7, 9, 9, 0, 0, 9],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0352_valid : lpqSparseCertificateCheck lpqOrder10Cert0352 = true := by
  decide +kernel

theorem lpqOrder10Cert0352_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0352 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0352_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0352.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0352 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0352 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0352 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0352 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0352 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0352 lpqOrder10Cert0352_semantic_valid) s

theorem lpqOrder10Cert0352_real_primal_bound (x : Fin lpqOrder10Cert0352.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0352 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0352 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0352 lpqOrder10Cert0352_valid x h

def lpqOrder10Cert0353 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 927,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 3, 2, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 1, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 8, 0, 0, 0, 7, 1, 7, 7, 7, 8, 8, 1, 1, 1, 7, 7, 2, 7, 7, 8, 8, 2, 2, 2, 7, 7, 7, 3, 7, 8, 8, 3, 3, 0, 7, 7, 7, 7, 4, 9, 9, 4, 0, 4, 8, 8, 8, 8, 9, 5, 8, 0, 5, 5, 8, 8, 8, 8, 9, 8, 6, 0, 6, 6, 7, 7, 7, 7, 7, 8, 8, 7, 0, 0, 8, 8, 8, 8, 7, 8, 8, 0, 8, 0, 9, 9, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0353_valid : lpqSparseCertificateCheck lpqOrder10Cert0353 = true := by
  decide +kernel

theorem lpqOrder10Cert0353_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0353 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0353_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0353.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0353 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0353 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0353 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0353 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0353 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0353 lpqOrder10Cert0353_semantic_valid) s

theorem lpqOrder10Cert0353_real_primal_bound (x : Fin lpqOrder10Cert0353.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0353 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0353 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0353 lpqOrder10Cert0353_valid x h

def lpqOrder10Cert0354 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 928,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 8, 0, 0, 0, 7, 1, 7, 7, 7, 8, 8, 1, 1, 1, 7, 7, 2, 7, 7, 8, 8, 2, 2, 2, 7, 7, 7, 3, 7, 8, 8, 3, 3, 3, 7, 7, 7, 7, 4, 9, 9, 4, 0, 4, 8, 8, 8, 8, 9, 5, 8, 0, 5, 5, 8, 8, 8, 8, 9, 8, 6, 0, 6, 6, 7, 7, 7, 7, 7, 8, 8, 7, 0, 0, 8, 8, 8, 8, 7, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0354_valid : lpqSparseCertificateCheck lpqOrder10Cert0354 = true := by
  decide +kernel

theorem lpqOrder10Cert0354_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0354 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0354_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0354.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0354 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0354 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0354 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0354 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0354 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0354 lpqOrder10Cert0354_semantic_valid) s

theorem lpqOrder10Cert0354_real_primal_bound (x : Fin lpqOrder10Cert0354.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0354 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0354 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0354 lpqOrder10Cert0354_valid x h

def lpqOrder10Cert0355 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 929,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 8, 8, 0, 0, 0, 7, 1, 7, 7, 7, 8, 8, 1, 1, 1, 7, 7, 2, 7, 7, 8, 8, 2, 2, 2, 7, 7, 7, 3, 7, 8, 8, 3, 3, 3, 7, 7, 7, 7, 4, 8, 8, 4, 4, 4, 8, 8, 8, 8, 8, 5, 8, 0, 5, 5, 8, 8, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 7, 8, 8, 7, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0355_valid : lpqSparseCertificateCheck lpqOrder10Cert0355 = true := by
  decide +kernel

theorem lpqOrder10Cert0355_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0355 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0355_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0355.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0355 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0355 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0355 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0355 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0355 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0355 lpqOrder10Cert0355_semantic_valid) s

theorem lpqOrder10Cert0355_real_primal_bound (x : Fin lpqOrder10Cert0355.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0355 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0355 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0355 lpqOrder10Cert0355_valid x h

def lpqOrder10Cert0356 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 931,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 4, 1, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 7, 9, 0, 0, 0, 7, 1, 7, 7, 7, 7, 9, 1, 1, 1, 7, 7, 2, 7, 7, 7, 9, 2, 2, 2, 7, 7, 7, 3, 7, 7, 9, 3, 3, 3, 7, 7, 7, 7, 4, 7, 9, 4, 4, 4, 7, 7, 7, 7, 7, 5, 9, 5, 5, 0, 9, 9, 9, 9, 9, 7, 6, 0, 0, 6, 7, 7, 7, 7, 7, 7, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 7, 9, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0356_valid : lpqSparseCertificateCheck lpqOrder10Cert0356 = true := by
  decide +kernel

theorem lpqOrder10Cert0356_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0356 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0356_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0356.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0356 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0356 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0356 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0356 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0356 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0356 lpqOrder10Cert0356_semantic_valid) s

theorem lpqOrder10Cert0356_real_primal_bound (x : Fin lpqOrder10Cert0356.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0356 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0356 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0356 lpqOrder10Cert0356_valid x h

def lpqOrder10Cert0357 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 932,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 7, 9, 0, 0, 0, 7, 1, 7, 7, 7, 7, 9, 1, 1, 1, 7, 7, 2, 7, 7, 7, 9, 2, 2, 2, 7, 7, 7, 3, 7, 7, 9, 3, 3, 3, 7, 7, 7, 7, 4, 7, 9, 4, 4, 4, 7, 7, 7, 7, 7, 5, 9, 5, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 7, 7, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0357_valid : lpqSparseCertificateCheck lpqOrder10Cert0357 = true := by
  decide +kernel

theorem lpqOrder10Cert0357_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0357 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0357_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0357.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0357 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0357 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0357 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0357 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0357 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0357 lpqOrder10Cert0357_semantic_valid) s

theorem lpqOrder10Cert0357_real_primal_bound (x : Fin lpqOrder10Cert0357.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0357 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0357 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0357 lpqOrder10Cert0357_valid x h

def lpqOrder10Cert0358 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 933,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 7), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 3, 2, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 1, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 7, 8, 0, 0, 0, 7, 1, 7, 7, 7, 7, 8, 1, 1, 1, 7, 7, 2, 7, 7, 7, 8, 2, 2, 2, 7, 7, 7, 3, 7, 7, 8, 3, 3, 3, 7, 7, 7, 7, 4, 7, 8, 4, 4, 0, 7, 7, 7, 7, 7, 5, 9, 5, 0, 5, 8, 8, 8, 8, 8, 9, 6, 0, 6, 6, 7, 7, 7, 7, 7, 7, 8, 7, 0, 0, 8, 8, 8, 8, 8, 7, 8, 0, 8, 0, 9, 9, 9, 9, 7, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0358_valid : lpqSparseCertificateCheck lpqOrder10Cert0358 = true := by
  decide +kernel

theorem lpqOrder10Cert0358_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0358 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0358_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0358.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0358 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0358 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0358 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0358 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0358 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0358 lpqOrder10Cert0358_semantic_valid) s

theorem lpqOrder10Cert0358_real_primal_bound (x : Fin lpqOrder10Cert0358.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0358 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0358 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0358 lpqOrder10Cert0358_valid x h

def lpqOrder10Cert0359 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 934,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 7, 8, 0, 0, 0, 7, 1, 7, 7, 7, 7, 8, 1, 1, 1, 7, 7, 2, 7, 7, 7, 8, 2, 2, 2, 7, 7, 7, 3, 7, 7, 8, 3, 3, 3, 7, 7, 7, 7, 4, 7, 8, 4, 4, 4, 7, 7, 7, 7, 7, 5, 9, 5, 0, 5, 8, 8, 8, 8, 8, 9, 6, 0, 6, 6, 7, 7, 7, 7, 7, 7, 8, 7, 0, 0, 8, 8, 8, 8, 8, 7, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0359_valid : lpqSparseCertificateCheck lpqOrder10Cert0359 = true := by
  decide +kernel

theorem lpqOrder10Cert0359_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0359 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0359_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0359.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0359 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0359 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0359 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0359 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0359 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0359 lpqOrder10Cert0359_semantic_valid) s

theorem lpqOrder10Cert0359_real_primal_bound (x : Fin lpqOrder10Cert0359.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0359 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0359 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0359 lpqOrder10Cert0359_valid x h

def lpqOrder10Cert0360 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 935,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 7, 8, 0, 0, 0, 7, 1, 7, 7, 7, 7, 8, 1, 1, 1, 7, 7, 2, 7, 7, 7, 8, 2, 2, 2, 7, 7, 7, 3, 7, 7, 8, 3, 3, 3, 7, 7, 7, 7, 4, 7, 8, 4, 4, 4, 7, 7, 7, 7, 7, 5, 8, 5, 5, 5, 8, 8, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 7, 7, 7, 8, 7, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0360_valid : lpqSparseCertificateCheck lpqOrder10Cert0360 = true := by
  decide +kernel

theorem lpqOrder10Cert0360_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0360 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0360_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0360.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0360 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0360 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0360 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0360 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0360 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0360 lpqOrder10Cert0360_semantic_valid) s

theorem lpqOrder10Cert0360_real_primal_bound (x : Fin lpqOrder10Cert0360.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0360 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0360 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0360 lpqOrder10Cert0360_valid x h

def lpqOrder10Cert0361 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 936,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 0, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 7, 7, 7, 0, 0, 0, 7, 1, 7, 7, 7, 7, 7, 1, 1, 1, 7, 7, 2, 7, 7, 7, 7, 2, 2, 2, 7, 7, 7, 3, 7, 7, 7, 3, 3, 3, 7, 7, 7, 7, 4, 7, 7, 4, 4, 4, 7, 7, 7, 7, 7, 5, 7, 5, 5, 5, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0361_valid : lpqSparseCertificateCheck lpqOrder10Cert0361 = true := by
  decide +kernel

theorem lpqOrder10Cert0361_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0361 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0361_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0361.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0361 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0361 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0361 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0361 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0361 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0361 lpqOrder10Cert0361_semantic_valid) s

theorem lpqOrder10Cert0361_real_primal_bound (x : Fin lpqOrder10Cert0361.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0361 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0361 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0361 lpqOrder10Cert0361_valid x h

def lpqOrder10Cert0362 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 950,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 3, 3, 3, 3, 4, 0, 4, 2, 3, 3, 1, 3, 3, 3, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9, 1, 9, 9, 9, 9, 0, 1, 2, 1, 9, 9, 2, 9, 9, 9, 0, 1, 2, 2, 9, 9, 9, 3, 9, 9, 0, 1, 2, 3, 9, 9, 9, 9, 4, 9, 0, 1, 2, 4, 9, 9, 9, 9, 9, 5, 0, 1, 2, 5, 6, 9, 9, 9, 9, 9, 6, 1, 2, 0, 9, 7, 9, 9, 9, 9, 0, 7, 2, 1, 9, 9, 8, 9, 9, 9, 0, 1, 8, 2, 9, 9, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (128, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0362_valid : lpqSparseCertificateCheck lpqOrder10Cert0362 = true := by
  decide +kernel

theorem lpqOrder10Cert0362_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0362 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0362_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0362.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0362 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0362 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0362 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0362 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0362 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0362 lpqOrder10Cert0362_semantic_valid) s

theorem lpqOrder10Cert0362_real_primal_bound (x : Fin lpqOrder10Cert0362.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0362 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0362 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0362 lpqOrder10Cert0362_valid x h

def lpqOrder10Cert0363 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 967,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 2, 2, 2, 3, 1, 3, 1, 2, 4, 0, 4, 4, 4, 3, 5, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 5, 3, 3, 3, 4, 0, 4, 2, 1, 3, 1, 3, 3, 3, 2, 4, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 8, 9, 9, 9, 0, 1, 0, 0, 9, 1, 8, 9, 9, 9, 0, 1, 0, 1, 8, 9, 2, 9, 9, 9, 0, 1, 2, 0, 9, 9, 8, 3, 9, 9, 0, 1, 0, 3, 9, 9, 8, 9, 4, 9, 0, 1, 0, 4, 9, 9, 8, 9, 9, 5, 0, 1, 0, 5, 6, 9, 8, 9, 9, 9, 6, 1, 0, 0, 9, 7, 8, 9, 9, 9, 0, 7, 0, 1, 8, 9, 8, 9, 9, 9, 0, 1, 8, 0, 9, 9, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(349, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0363_valid : lpqSparseCertificateCheck lpqOrder10Cert0363 = true := by
  decide +kernel

theorem lpqOrder10Cert0363_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0363 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0363_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0363.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0363 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0363 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0363 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0363 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0363 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0363 lpqOrder10Cert0363_semantic_valid) s

theorem lpqOrder10Cert0363_real_primal_bound (x : Fin lpqOrder10Cert0363.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0363 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0363 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0363 lpqOrder10Cert0363_valid x h

def lpqOrder10Cert0364 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 970,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 4, 4, 1, 5, 1, 3, 4, 0, 2, 2, 2, 2, 5, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 3, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 5, 3, 5, 5, 5, 0, 6, 2, 4, 5, 1, 3, 3, 3, 3, 6, 0, 4, 2, 1, 3, 1, 3, 3, 3, 2, 4, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 9, 8, 9, 9, 9, 0, 1, 0, 2, 8, 1, 9, 9, 9, 9, 0, 1, 2, 1, 8, 9, 2, 9, 9, 9, 0, 1, 2, 2, 8, 9, 9, 3, 9, 9, 0, 1, 2, 3, 8, 9, 9, 9, 4, 9, 0, 1, 2, 4, 8, 9, 9, 9, 9, 5, 0, 1, 2, 5, 6, 9, 8, 9, 9, 9, 6, 1, 0, 2, 8, 7, 9, 9, 9, 9, 0, 7, 2, 1, 8, 9, 8, 9, 9, 9, 0, 1, 8, 2, 8, 9, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(0, 1), (0, 3), (0, 4), (0, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(349, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0364_valid : lpqSparseCertificateCheck lpqOrder10Cert0364 = true := by
  decide +kernel

theorem lpqOrder10Cert0364_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0364 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0364_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0364.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0364 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0364 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0364 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0364 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0364 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0364 lpqOrder10Cert0364_semantic_valid) s

theorem lpqOrder10Cert0364_real_primal_bound (x : Fin lpqOrder10Cert0364.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0364 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0364 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0364 lpqOrder10Cert0364_valid x h

def lpqOrder10Cert0365 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 971,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 3, 3, 3, 3, 4, 0, 4, 2, 1, 3, 1, 3, 3, 3, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 8, 9, 9, 9, 0, 1, 0, 0, 9, 1, 9, 9, 9, 9, 0, 1, 0, 1, 8, 9, 2, 9, 9, 9, 0, 1, 2, 2, 9, 9, 9, 3, 9, 9, 0, 1, 0, 3, 9, 9, 9, 9, 4, 9, 0, 1, 0, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 9, 8, 9, 9, 9, 6, 1, 0, 0, 9, 7, 9, 9, 9, 9, 0, 7, 0, 1, 8, 9, 8, 9, 9, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0365_valid : lpqSparseCertificateCheck lpqOrder10Cert0365 = true := by
  decide +kernel

theorem lpqOrder10Cert0365_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0365 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0365_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0365.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0365 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0365 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0365 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0365 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0365 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0365 lpqOrder10Cert0365_semantic_valid) s

theorem lpqOrder10Cert0365_real_primal_bound (x : Fin lpqOrder10Cert0365.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0365 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0365 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0365 lpqOrder10Cert0365_valid x h

def lpqOrder10Cert0366 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 985,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 4, 3, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 3, 1, 3, 2, 4, 4, 0, 2, 2, 3, 5, 3, 1, 2, 4, 4, 2, 0, 2, 3, 5, 3, 1, 2, 4, 4, 2, 2, 0, 3, 5, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 3, 5, 5, 5, 4, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 0, 8, 1, 8, 9, 9, 9, 0, 1, 1, 0, 8, 8, 2, 9, 9, 9, 0, 1, 2, 0, 9, 8, 8, 3, 9, 9, 0, 1, 0, 3, 9, 8, 8, 9, 4, 9, 0, 1, 0, 4, 9, 8, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 0, 8, 7, 8, 9, 9, 9, 0, 7, 1, 0, 8, 8, 8, 9, 9, 9, 0, 1, 8, 0, 9, 8, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(195, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0366_valid : lpqSparseCertificateCheck lpqOrder10Cert0366 = true := by
  decide +kernel

theorem lpqOrder10Cert0366_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0366 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0366_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0366.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0366 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0366 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0366 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0366 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0366 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0366 lpqOrder10Cert0366_semantic_valid) s

theorem lpqOrder10Cert0366_real_primal_bound (x : Fin lpqOrder10Cert0366.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0366 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0366 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0366 lpqOrder10Cert0366_valid x h

def lpqOrder10Cert0367 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 986,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 3, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 0, 8, 1, 8, 9, 9, 9, 0, 1, 1, 1, 8, 8, 2, 9, 9, 9, 0, 1, 2, 0, 9, 9, 8, 3, 9, 9, 0, 1, 0, 3, 9, 9, 8, 9, 4, 9, 0, 1, 0, 4, 9, 9, 8, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 0, 8, 7, 8, 9, 9, 9, 0, 7, 1, 1, 8, 8, 8, 9, 9, 9, 0, 1, 8, 0, 9, 9, 8, 9, 9, 9, 0, 1, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0367_valid : lpqSparseCertificateCheck lpqOrder10Cert0367 = true := by
  decide +kernel

theorem lpqOrder10Cert0367_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0367 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0367_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0367.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0367 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0367 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0367 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0367 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0367 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0367 lpqOrder10Cert0367_semantic_valid) s

theorem lpqOrder10Cert0367_real_primal_bound (x : Fin lpqOrder10Cert0367.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0367 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0367 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0367 lpqOrder10Cert0367_valid x h

def lpqOrder10Cert0368 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 987,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 3, 1, 3, 2, 0, 2, 4, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 4, 4, 2, 0, 2, 2, 5, 5, 3, 1, 4, 4, 2, 2, 0, 2, 5, 5, 3, 1, 4, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 5, 5, 5, 0, 4, 2, 4, 3, 1, 3, 5, 5, 5, 4, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 2, 8, 1, 8, 9, 9, 9, 0, 1, 1, 2, 8, 8, 2, 9, 9, 9, 0, 1, 2, 2, 8, 8, 9, 3, 9, 9, 0, 1, 2, 3, 8, 8, 9, 9, 4, 9, 0, 1, 2, 4, 8, 8, 9, 9, 9, 5, 0, 1, 2, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 2, 8, 7, 8, 9, 9, 9, 0, 7, 1, 2, 8, 8, 8, 9, 9, 9, 0, 1, 8, 2, 8, 8, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (2 : ℚ))), (284, ((25 : ℚ) / (2 : ℚ))), (479, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0368_valid : lpqSparseCertificateCheck lpqOrder10Cert0368 = true := by
  decide +kernel

theorem lpqOrder10Cert0368_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0368 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0368_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0368.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0368 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0368 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0368 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0368 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0368 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0368 lpqOrder10Cert0368_semantic_valid) s

theorem lpqOrder10Cert0368_real_primal_bound (x : Fin lpqOrder10Cert0368.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0368 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0368 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0368 lpqOrder10Cert0368_valid x h

def lpqOrder10Cert0369 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 988,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 5, 3, 1, 2, 4, 2, 2, 0, 2, 3, 5, 3, 1, 2, 4, 2, 2, 2, 0, 3, 5, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 3, 5, 5, 5, 4, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 0, 8, 1, 8, 9, 9, 9, 0, 1, 1, 0, 8, 8, 2, 9, 9, 9, 0, 1, 2, 2, 9, 8, 9, 3, 9, 9, 0, 1, 0, 3, 9, 8, 9, 9, 4, 9, 0, 1, 0, 4, 9, 8, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 0, 8, 7, 8, 9, 9, 9, 0, 7, 1, 0, 8, 8, 8, 9, 9, 9, 0, 1, 8, 0, 9, 8, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0369_valid : lpqSparseCertificateCheck lpqOrder10Cert0369 = true := by
  decide +kernel

theorem lpqOrder10Cert0369_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0369 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0369_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0369.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0369 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0369 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0369 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0369 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0369 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0369 lpqOrder10Cert0369_semantic_valid) s

theorem lpqOrder10Cert0369_real_primal_bound (x : Fin lpqOrder10Cert0369.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0369 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0369 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0369 lpqOrder10Cert0369_valid x h

def lpqOrder10Cert0370 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 989,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 3, 3, 3, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 0, 8, 1, 8, 9, 9, 9, 0, 1, 1, 1, 8, 8, 2, 9, 9, 9, 0, 1, 2, 2, 9, 9, 9, 3, 9, 9, 0, 1, 0, 3, 9, 9, 9, 9, 4, 9, 0, 1, 0, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 0, 8, 7, 8, 9, 9, 9, 0, 7, 1, 1, 8, 8, 8, 9, 9, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0370_valid : lpqSparseCertificateCheck lpqOrder10Cert0370 = true := by
  decide +kernel

theorem lpqOrder10Cert0370_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0370 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0370_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0370.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0370 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0370 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0370 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0370 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0370 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0370 lpqOrder10Cert0370_semantic_valid) s

theorem lpqOrder10Cert0370_real_primal_bound (x : Fin lpqOrder10Cert0370.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0370 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0370 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0370 lpqOrder10Cert0370_valid x h

def lpqOrder10Cert0371 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 994,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 5, 5, 5, 3, 1, 1, 4, 2, 2, 0, 5, 5, 5, 3, 3, 1, 4, 3, 5, 5, 0, 2, 2, 2, 6, 4, 1, 3, 5, 5, 2, 0, 2, 2, 6, 4, 1, 3, 5, 5, 2, 2, 0, 2, 6, 4, 1, 1, 3, 3, 2, 2, 2, 0, 4, 2, 1, 3, 1, 3, 6, 6, 6, 4, 0, 2, 5, 1, 1, 1, 4, 4, 4, 2, 2, 0, 3, 2, 4, 4, 1, 1, 1, 1, 5, 3, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 6, 8, 1, 8, 9, 9, 9, 0, 1, 1, 6, 8, 8, 2, 9, 9, 9, 0, 1, 2, 6, 6, 8, 8, 3, 9, 9, 9, 1, 0, 3, 6, 8, 8, 9, 4, 9, 9, 1, 0, 4, 6, 8, 8, 9, 9, 5, 9, 1, 0, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 6, 8, 7, 8, 9, 9, 9, 0, 7, 1, 6, 8, 8, 8, 9, 9, 9, 0, 1, 8, 6, 6, 8, 8, 9, 9, 9, 9, 1, 0, 9],
  demands := [(1, 9), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(195, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0371_valid : lpqSparseCertificateCheck lpqOrder10Cert0371 = true := by
  decide +kernel

theorem lpqOrder10Cert0371_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0371 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0371_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0371.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0371 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0371 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0371 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0371 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0371 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0371 lpqOrder10Cert0371_semantic_valid) s

theorem lpqOrder10Cert0371_real_primal_bound (x : Fin lpqOrder10Cert0371.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0371 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0371 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0371 lpqOrder10Cert0371_valid x h

def lpqOrder10Cert0372 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1003,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 5, 5, 5, 3, 3, 1, 4, 3, 3, 5, 0, 2, 2, 2, 2, 4, 1, 3, 3, 5, 2, 0, 2, 2, 2, 4, 1, 3, 3, 5, 2, 2, 0, 2, 2, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 4, 4, 4, 2, 2, 0, 3, 2, 2, 4, 1, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 9, 0, 6, 8, 1, 8, 9, 9, 9, 9, 1, 1, 7, 8, 8, 2, 9, 9, 9, 0, 1, 2, 6, 6, 7, 8, 3, 9, 9, 9, 9, 0, 3, 6, 7, 8, 9, 4, 9, 9, 9, 0, 4, 6, 7, 8, 9, 9, 5, 9, 9, 0, 5, 6, 8, 8, 9, 9, 9, 6, 9, 0, 6, 8, 7, 8, 9, 9, 9, 9, 7, 1, 7, 8, 8, 8, 9, 9, 9, 0, 1, 8, 6, 6, 7, 8, 9, 9, 9, 9, 9, 0, 9],
  demands := [(2, 9), (3, 8), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(381, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0372_valid : lpqSparseCertificateCheck lpqOrder10Cert0372 = true := by
  decide +kernel

theorem lpqOrder10Cert0372_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0372 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0372_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0372.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0372 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0372 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0372 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0372 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0372 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0372 lpqOrder10Cert0372_semantic_valid) s

theorem lpqOrder10Cert0372_real_primal_bound (x : Fin lpqOrder10Cert0372.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0372 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0372 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0372 lpqOrder10Cert0372_valid x h

def lpqOrder10Cert0373 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1005,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 4, 2, 1, 3, 3, 3, 2, 0, 2, 2, 4, 2, 1, 3, 3, 3, 2, 2, 0, 2, 4, 2, 1, 1, 3, 3, 2, 2, 2, 0, 4, 2, 1, 3, 1, 3, 4, 4, 4, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 3, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 1, 0, 6, 8, 1, 8, 9, 9, 9, 0, 1, 1, 8, 8, 8, 2, 9, 9, 9, 0, 1, 2, 8, 6, 8, 8, 3, 9, 9, 9, 1, 9, 3, 6, 8, 8, 9, 4, 9, 9, 1, 9, 4, 6, 8, 8, 9, 9, 5, 9, 1, 9, 5, 6, 8, 8, 9, 9, 9, 6, 1, 0, 6, 8, 7, 8, 9, 9, 9, 0, 7, 1, 8, 8, 8, 8, 9, 9, 9, 0, 1, 8, 8, 6, 8, 8, 9, 9, 9, 9, 1, 9, 9],
  demands := [(3, 7), (4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(64, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0373_valid : lpqSparseCertificateCheck lpqOrder10Cert0373 = true := by
  decide +kernel

theorem lpqOrder10Cert0373_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0373 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0373_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0373.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0373 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0373 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0373 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0373 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0373 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0373 lpqOrder10Cert0373_semantic_valid) s

theorem lpqOrder10Cert0373_real_primal_bound (x : Fin lpqOrder10Cert0373.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0373 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0373 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0373 lpqOrder10Cert0373_valid x h

def lpqOrder10Cert0374 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1008,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 3, 3, 3, 0, 2, 2, 2, 2, 2, 1, 3, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 3, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 9, 9, 9, 0, 9, 0, 6, 8, 1, 8, 9, 9, 9, 9, 1, 1, 7, 8, 8, 2, 9, 9, 9, 0, 1, 2, 8, 6, 7, 8, 3, 9, 9, 9, 9, 9, 3, 6, 7, 8, 9, 4, 9, 9, 9, 9, 4, 6, 7, 8, 9, 9, 5, 9, 9, 9, 5, 6, 8, 8, 9, 9, 9, 6, 9, 0, 6, 8, 7, 8, 9, 9, 9, 9, 7, 1, 7, 8, 8, 8, 9, 9, 9, 0, 1, 8, 8, 6, 7, 8, 9, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0374_valid : lpqSparseCertificateCheck lpqOrder10Cert0374 = true := by
  decide +kernel

theorem lpqOrder10Cert0374_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0374 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0374_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0374.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0374 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0374 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0374 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0374 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0374 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0374 lpqOrder10Cert0374_semantic_valid) s

theorem lpqOrder10Cert0374_real_primal_bound (x : Fin lpqOrder10Cert0374.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0374 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0374 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0374 lpqOrder10Cert0374_valid x h

def lpqOrder10Cert0375 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1027,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 3, 1, 2, 0, 2, 4, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 4, 4, 2, 0, 4, 4, 5, 5, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 4, 4, 2, 3, 1, 3, 5, 3, 3, 4, 0, 4, 2, 3, 3, 1, 1, 3, 3, 4, 4, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 8, 9, 9, 0, 1, 2, 0, 9, 1, 9, 8, 9, 9, 0, 1, 2, 1, 9, 9, 2, 8, 9, 9, 0, 1, 2, 2, 9, 9, 8, 3, 9, 9, 0, 1, 3, 2, 9, 9, 9, 8, 4, 9, 0, 1, 2, 4, 9, 9, 9, 8, 9, 5, 0, 1, 2, 5, 6, 9, 9, 8, 9, 9, 6, 1, 2, 0, 9, 7, 9, 8, 9, 9, 0, 7, 2, 1, 9, 9, 8, 8, 9, 9, 0, 1, 8, 2, 9, 9, 9, 8, 9, 9, 0, 1, 2, 9],
  demands := [(0, 3), (1, 3), (3, 4), (3, 5), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0375_valid : lpqSparseCertificateCheck lpqOrder10Cert0375 = true := by
  decide +kernel

theorem lpqOrder10Cert0375_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0375 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0375_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0375.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0375 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0375 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0375 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0375 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0375 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0375 lpqOrder10Cert0375_semantic_valid) s

theorem lpqOrder10Cert0375_real_primal_bound (x : Fin lpqOrder10Cert0375.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0375 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0375 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0375 lpqOrder10Cert0375_valid x h

def lpqOrder10Cert0376 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1030,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 4, 2, 3, 1, 3, 3, 3, 3, 4, 0, 4, 2, 3, 3, 1, 1, 3, 3, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 9, 0, 1, 2, 0, 9, 1, 9, 9, 9, 9, 0, 1, 2, 1, 9, 9, 2, 8, 9, 9, 0, 1, 2, 2, 9, 9, 8, 3, 9, 9, 0, 1, 3, 3, 9, 9, 9, 9, 4, 9, 0, 1, 2, 4, 9, 9, 9, 9, 9, 5, 0, 1, 2, 5, 6, 9, 9, 9, 9, 9, 6, 1, 2, 0, 9, 7, 9, 9, 9, 9, 0, 7, 2, 1, 9, 9, 8, 8, 9, 9, 0, 1, 8, 2, 9, 9, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0376_valid : lpqSparseCertificateCheck lpqOrder10Cert0376 = true := by
  decide +kernel

theorem lpqOrder10Cert0376_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0376 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0376_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0376.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0376 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0376 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0376 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0376 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0376 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0376 lpqOrder10Cert0376_semantic_valid) s

theorem lpqOrder10Cert0376_real_primal_bound (x : Fin lpqOrder10Cert0376.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0376 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0376 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0376 lpqOrder10Cert0376_valid x h

def lpqOrder10Cert0377 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1036,
  edges := [(0, 6), (0, 9), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 1, 1, 0, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 2, 2, 1, 3, 2, 1, 2, 0, 3, 3, 2, 2, 3, 1, 2, 1, 3, 3, 0, 2, 3, 3, 4, 4, 1, 2, 3, 3, 2, 0, 3, 3, 4, 4, 1, 2, 2, 2, 3, 3, 0, 2, 3, 3, 2, 1, 2, 2, 3, 3, 2, 0, 3, 3, 2, 1, 1, 3, 4, 4, 3, 3, 0, 4, 3, 2, 3, 1, 4, 4, 3, 3, 4, 0, 3, 2, 2, 2, 1, 1, 2, 2, 3, 3, 0, 1, 1, 1, 2, 2, 1, 1, 2, 2, 1, 0],
  parents := [0, 9, 8, 8, 9, 9, 0, 1, 9, 0, 9, 1, 8, 8, 9, 9, 0, 1, 9, 1, 9, 9, 2, 8, 9, 9, 0, 1, 2, 8, 9, 9, 8, 3, 9, 9, 0, 1, 3, 8, 9, 9, 8, 8, 4, 9, 0, 1, 9, 4, 9, 9, 8, 8, 9, 5, 0, 1, 9, 5, 6, 9, 8, 8, 9, 9, 6, 1, 9, 0, 9, 7, 8, 8, 9, 9, 0, 7, 9, 1, 9, 9, 8, 8, 9, 9, 0, 1, 8, 8, 9, 9, 8, 8, 9, 9, 0, 1, 9, 9],
  demands := [(2, 6), (2, 7), (3, 6), (3, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (134, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0377_valid : lpqSparseCertificateCheck lpqOrder10Cert0377 = true := by
  decide +kernel

theorem lpqOrder10Cert0377_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0377 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0377_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0377.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0377 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0377 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0377 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0377 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0377 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0377 lpqOrder10Cert0377_semantic_valid) s

theorem lpqOrder10Cert0377_real_primal_bound (x : Fin lpqOrder10Cert0377.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0377 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0377 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0377 lpqOrder10Cert0377_valid x h

def lpqOrder10Cert0378 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1045,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 2, 2, 3, 1, 3, 1, 2, 4, 0, 2, 4, 4, 3, 5, 1, 3, 2, 4, 2, 0, 4, 4, 3, 5, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 5, 5, 3, 3, 4, 0, 4, 2, 1, 3, 1, 1, 3, 3, 2, 4, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 9, 0, 1, 0, 0, 9, 1, 8, 8, 9, 9, 0, 1, 0, 1, 8, 9, 2, 8, 9, 9, 0, 1, 2, 0, 8, 9, 8, 3, 9, 9, 0, 1, 3, 0, 9, 9, 8, 8, 4, 9, 0, 1, 0, 4, 9, 9, 8, 8, 9, 5, 0, 1, 0, 5, 6, 9, 8, 8, 9, 9, 6, 1, 0, 0, 9, 7, 8, 8, 9, 9, 0, 7, 0, 1, 8, 9, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 8, 8, 9, 9, 0, 1, 0, 9],
  demands := [(1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(345, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0378_valid : lpqSparseCertificateCheck lpqOrder10Cert0378 = true := by
  decide +kernel

theorem lpqOrder10Cert0378_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0378 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0378_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0378.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0378 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0378 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0378 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0378 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0378 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0378 lpqOrder10Cert0378_semantic_valid) s

theorem lpqOrder10Cert0378_real_primal_bound (x : Fin lpqOrder10Cert0378.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0378 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0378 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0378 lpqOrder10Cert0378_valid x h

def lpqOrder10Cert0379 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1047,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 4, 1, 5, 1, 3, 4, 0, 2, 4, 2, 2, 5, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 4, 4, 3, 5, 1, 3, 4, 2, 2, 4, 0, 2, 5, 3, 3, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 5, 3, 3, 5, 5, 0, 6, 2, 4, 5, 1, 3, 5, 3, 3, 6, 0, 4, 2, 1, 3, 1, 1, 3, 3, 2, 4, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 9, 0, 1, 0, 2, 8, 1, 9, 8, 9, 9, 0, 1, 2, 1, 8, 9, 2, 8, 9, 9, 0, 1, 2, 2, 8, 9, 8, 3, 9, 9, 0, 1, 3, 2, 8, 9, 9, 8, 4, 9, 0, 1, 2, 4, 8, 9, 9, 8, 9, 5, 0, 1, 2, 5, 6, 9, 8, 8, 9, 9, 6, 1, 0, 2, 8, 7, 9, 8, 9, 9, 0, 7, 2, 1, 8, 9, 8, 8, 9, 9, 0, 1, 8, 2, 8, 9, 9, 8, 9, 9, 0, 1, 2, 9],
  demands := [(0, 1), (0, 4), (0, 5), (1, 3), (3, 4), (3, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(345, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0379_valid : lpqSparseCertificateCheck lpqOrder10Cert0379 = true := by
  decide +kernel

theorem lpqOrder10Cert0379_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0379 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0379_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0379.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0379 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0379 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0379 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0379 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0379 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0379 lpqOrder10Cert0379_semantic_valid) s

theorem lpqOrder10Cert0379_real_primal_bound (x : Fin lpqOrder10Cert0379.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0379 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0379 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0379 lpqOrder10Cert0379_valid x h

def lpqOrder10Cert0380 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1048,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 4, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 4, 4, 3, 5, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 3, 5, 3, 3, 4, 0, 4, 2, 1, 3, 1, 1, 3, 3, 2, 4, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 9, 0, 1, 0, 0, 9, 1, 9, 8, 9, 9, 0, 1, 0, 1, 8, 9, 2, 8, 9, 9, 0, 1, 2, 2, 8, 9, 8, 3, 9, 9, 0, 1, 3, 0, 9, 9, 9, 8, 4, 9, 0, 1, 0, 4, 9, 9, 9, 8, 9, 5, 0, 1, 0, 5, 6, 9, 8, 8, 9, 9, 6, 1, 0, 0, 9, 7, 9, 8, 9, 9, 0, 7, 0, 1, 8, 9, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 9, 8, 9, 9, 0, 1, 0, 9],
  demands := [(1, 3), (3, 4), (3, 5), (6, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0380_valid : lpqSparseCertificateCheck lpqOrder10Cert0380 = true := by
  decide +kernel

theorem lpqOrder10Cert0380_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0380 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0380_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0380.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0380 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0380 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0380 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0380 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0380 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0380 lpqOrder10Cert0380_semantic_valid) s

theorem lpqOrder10Cert0380_real_primal_bound (x : Fin lpqOrder10Cert0380.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0380 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0380 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0380 lpqOrder10Cert0380_valid x h

def lpqOrder10Cert0381 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1051,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 4, 1, 5, 1, 3, 4, 0, 2, 2, 2, 2, 5, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 5, 3, 3, 5, 5, 0, 6, 2, 4, 5, 1, 3, 3, 3, 3, 6, 0, 4, 2, 1, 3, 1, 1, 3, 3, 2, 4, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 9, 0, 1, 0, 2, 8, 1, 9, 9, 9, 9, 0, 1, 2, 1, 8, 9, 2, 8, 9, 9, 0, 1, 2, 2, 8, 9, 8, 3, 9, 9, 0, 1, 3, 3, 8, 9, 9, 9, 4, 9, 0, 1, 2, 4, 8, 9, 9, 9, 9, 5, 0, 1, 2, 5, 6, 9, 8, 8, 9, 9, 6, 1, 0, 2, 8, 7, 9, 9, 9, 9, 0, 7, 2, 1, 8, 9, 8, 8, 9, 9, 0, 1, 8, 2, 8, 9, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(0, 1), (0, 4), (0, 5), (6, 7), (6, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(64, ((24 : ℚ) / (1 : ℚ))), (345, ((1 : ℚ) / (1 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0381_valid : lpqSparseCertificateCheck lpqOrder10Cert0381 = true := by
  decide +kernel

theorem lpqOrder10Cert0381_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0381 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0381_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0381.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0381 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0381 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0381 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0381 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0381 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0381 lpqOrder10Cert0381_semantic_valid) s

theorem lpqOrder10Cert0381_real_primal_bound (x : Fin lpqOrder10Cert0381.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0381 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0381 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0381 lpqOrder10Cert0381_valid x h

def lpqOrder10Cert0382 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1052,
  edges := [(0, 6), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 4, 2, 2, 3, 1, 3, 3, 3, 3, 4, 0, 4, 2, 1, 3, 1, 1, 3, 3, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 9, 0, 1, 0, 0, 9, 1, 9, 9, 9, 9, 0, 1, 0, 1, 8, 9, 2, 8, 9, 9, 0, 1, 2, 2, 8, 9, 8, 3, 9, 9, 0, 1, 3, 3, 9, 9, 9, 9, 4, 9, 0, 1, 0, 4, 9, 9, 9, 9, 9, 5, 0, 1, 0, 5, 6, 9, 8, 8, 9, 9, 6, 1, 0, 0, 9, 7, 9, 9, 9, 9, 0, 7, 0, 1, 8, 9, 8, 8, 9, 9, 0, 1, 8, 0, 9, 9, 9, 9, 9, 9, 0, 1, 0, 9],
  demands := [(6, 7), (7, 8)],
  weights := [25, 25],
  dualCuts := [(65, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0382_valid : lpqSparseCertificateCheck lpqOrder10Cert0382 = true := by
  decide +kernel

theorem lpqOrder10Cert0382_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0382 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0382_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0382.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0382 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0382 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0382 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0382 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0382 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0382 lpqOrder10Cert0382_semantic_valid) s

theorem lpqOrder10Cert0382_real_primal_bound (x : Fin lpqOrder10Cert0382.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0382 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0382 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0382 lpqOrder10Cert0382_valid x h

def lpqOrder10Cert0383 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1062,
  edges := [(0, 6), (0, 8), (1, 7), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 1, 0, 0, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 2, 2, 3, 3, 1, 4, 1, 2, 3, 0, 5, 5, 2, 2, 2, 1, 4, 1, 2, 5, 0, 2, 5, 5, 3, 6, 1, 4, 2, 5, 2, 0, 5, 5, 3, 6, 1, 4, 3, 2, 5, 5, 0, 2, 2, 3, 4, 1, 3, 2, 5, 5, 2, 0, 2, 3, 4, 1, 1, 2, 3, 3, 2, 2, 0, 3, 2, 1, 4, 1, 6, 6, 3, 3, 3, 0, 5, 2, 1, 4, 1, 1, 4, 4, 2, 5, 0, 3, 2, 1, 4, 4, 1, 1, 1, 2, 3, 0],
  parents := [0, 9, 8, 8, 9, 9, 0, 1, 0, 6, 6, 1, 8, 8, 9, 9, 9, 1, 0, 1, 8, 9, 2, 8, 9, 9, 0, 1, 2, 6, 8, 9, 8, 3, 9, 9, 0, 1, 3, 6, 6, 9, 8, 8, 4, 9, 9, 1, 0, 4, 6, 9, 8, 8, 9, 5, 9, 1, 0, 5, 6, 9, 8, 8, 9, 9, 6, 1, 0, 6, 6, 7, 8, 8, 9, 9, 9, 7, 0, 1, 8, 9, 8, 8, 9, 9, 0, 1, 8, 6, 6, 9, 8, 8, 9, 9, 9, 1, 0, 9],
  demands := [(0, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 49, 25, 49, 25, 25, 25],
  dualCuts := [(345, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0383_valid : lpqSparseCertificateCheck lpqOrder10Cert0383 = true := by
  decide +kernel

theorem lpqOrder10Cert0383_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0383 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0383_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0383.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0383 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0383 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0383 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0383 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0383 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0383 lpqOrder10Cert0383_semantic_valid) s

theorem lpqOrder10Cert0383_real_primal_bound (x : Fin lpqOrder10Cert0383.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0383 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0383 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0383 lpqOrder10Cert0383_valid x h

end Erdos23
