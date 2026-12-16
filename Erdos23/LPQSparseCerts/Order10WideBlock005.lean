module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0240 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 763,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 9, 9, 8, 9, 1, 0, 1, 7, 7, 2, 9, 9, 8, 9, 2, 0, 2, 8, 9, 9, 3, 8, 8, 9, 0, 3, 3, 8, 9, 9, 8, 4, 8, 9, 0, 4, 4, 8, 7, 7, 8, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 7, 7, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(1, 5), (2, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0240_valid : lpqSparseCertificateCheck lpqOrder10Cert0240 = true := by
  decide +kernel

theorem lpqOrder10Cert0240_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0240 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0240_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0240.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0240 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0240 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0240 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0240 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0240 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0240 lpqOrder10Cert0240_semantic_valid) s

theorem lpqOrder10Cert0240_real_primal_bound (x : Fin lpqOrder10Cert0240.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0240 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0240 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0240 lpqOrder10Cert0240_valid x h

def lpqOrder10Cert0241 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 764,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 4, 4, 1, 3, 3, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 4, 4, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 2, 3, 1, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 0, 0, 7, 7, 2, 8, 8, 8, 9, 2, 0, 0, 8, 7, 7, 3, 8, 8, 9, 0, 3, 3, 8, 7, 7, 8, 4, 8, 9, 0, 4, 4, 8, 7, 7, 8, 8, 5, 9, 0, 5, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 7, 7, 8, 8, 8, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0241_valid : lpqSparseCertificateCheck lpqOrder10Cert0241 = true := by
  decide +kernel

theorem lpqOrder10Cert0241_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0241 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0241_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0241.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0241 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0241 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0241 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0241 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0241 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0241 lpqOrder10Cert0241_semantic_valid) s

theorem lpqOrder10Cert0241_real_primal_bound (x : Fin lpqOrder10Cert0241.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0241 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0241 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0241 lpqOrder10Cert0241_valid x h

def lpqOrder10Cert0242 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 765,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 4, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 3, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 1, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 8, 9, 2, 0, 1, 8, 9, 7, 3, 8, 8, 9, 0, 3, 3, 8, 9, 7, 8, 4, 8, 9, 0, 4, 4, 8, 9, 7, 8, 8, 5, 9, 0, 5, 5, 7, 9, 7, 9, 9, 9, 6, 1, 3, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 1, 8, 7, 7, 8, 8, 8, 9, 0, 8, 3, 7, 9, 7, 9, 9, 9, 9, 1, 3, 9],
  demands := [(0, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0242_valid : lpqSparseCertificateCheck lpqOrder10Cert0242 = true := by
  decide +kernel

theorem lpqOrder10Cert0242_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0242 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0242_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0242.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0242 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0242 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0242 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0242 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0242 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0242 lpqOrder10Cert0242_semantic_valid) s

theorem lpqOrder10Cert0242_real_primal_bound (x : Fin lpqOrder10Cert0242.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0242 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0242 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0242 lpqOrder10Cert0242_valid x h

def lpqOrder10Cert0243 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 766,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 8, 9, 2, 0, 0, 8, 9, 7, 3, 8, 8, 9, 0, 3, 3, 8, 9, 7, 8, 4, 8, 9, 0, 4, 4, 8, 9, 7, 8, 8, 5, 9, 0, 5, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 7, 7, 8, 8, 8, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0243_valid : lpqSparseCertificateCheck lpqOrder10Cert0243 = true := by
  decide +kernel

theorem lpqOrder10Cert0243_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0243 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0243_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0243.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0243 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0243 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0243 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0243 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0243 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0243 lpqOrder10Cert0243_semantic_valid) s

theorem lpqOrder10Cert0243_real_primal_bound (x : Fin lpqOrder10Cert0243.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0243 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0243 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0243 lpqOrder10Cert0243_valid x h

def lpqOrder10Cert0244 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 767,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 4, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 1, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 9, 9, 3, 8, 8, 9, 0, 3, 3, 8, 9, 9, 8, 4, 8, 9, 0, 4, 4, 8, 9, 9, 8, 8, 5, 9, 0, 5, 5, 7, 9, 9, 9, 9, 9, 6, 1, 3, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 1, 8, 7, 7, 8, 8, 8, 9, 0, 8, 3, 7, 9, 9, 9, 9, 9, 9, 1, 3, 9],
  demands := [(0, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0244_valid : lpqSparseCertificateCheck lpqOrder10Cert0244 = true := by
  decide +kernel

theorem lpqOrder10Cert0244_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0244 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0244_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0244.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0244 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0244 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0244 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0244 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0244 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0244 lpqOrder10Cert0244_semantic_valid) s

theorem lpqOrder10Cert0244_real_primal_bound (x : Fin lpqOrder10Cert0244.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0244 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0244 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0244 lpqOrder10Cert0244_valid x h

def lpqOrder10Cert0245 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 768,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 9, 9, 3, 8, 8, 9, 0, 3, 3, 8, 9, 9, 8, 4, 8, 9, 0, 4, 4, 8, 9, 9, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 7, 7, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0245_valid : lpqSparseCertificateCheck lpqOrder10Cert0245 = true := by
  decide +kernel

theorem lpqOrder10Cert0245_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0245 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0245_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0245.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0245 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0245 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0245 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0245 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0245 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0245 lpqOrder10Cert0245_semantic_valid) s

theorem lpqOrder10Cert0245_real_primal_bound (x : Fin lpqOrder10Cert0245.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0245 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0245 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0245 lpqOrder10Cert0245_valid x h

def lpqOrder10Cert0246 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 774,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 4, 2, 4, 0, 2, 3, 3, 1, 2, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 2, 0, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 7, 9, 8, 5, 9, 0, 0, 5, 9, 9, 7, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 9, 8, 9, 9, 0, 0, 9],
  demands := [(2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0246_valid : lpqSparseCertificateCheck lpqOrder10Cert0246 = true := by
  decide +kernel

theorem lpqOrder10Cert0246_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0246 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0246_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0246.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0246 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0246 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0246 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0246 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0246 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0246 lpqOrder10Cert0246_semantic_valid) s

theorem lpqOrder10Cert0246_real_primal_bound (x : Fin lpqOrder10Cert0246.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0246 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0246 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0246 lpqOrder10Cert0246_valid x h

def lpqOrder10Cert0247 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 775,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 4, 3, 1, 3, 2, 2, 4, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 1, 1, 3, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 1, 7, 7, 2, 8, 8, 8, 9, 2, 0, 0, 8, 8, 7, 3, 8, 8, 9, 0, 3, 3, 8, 8, 7, 8, 4, 8, 9, 0, 4, 4, 8, 8, 7, 8, 8, 5, 9, 0, 5, 0, 9, 9, 7, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 7, 8, 8, 8, 9, 0, 8, 0, 9, 9, 7, 9, 9, 8, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0247_valid : lpqSparseCertificateCheck lpqOrder10Cert0247 = true := by
  decide +kernel

theorem lpqOrder10Cert0247_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0247 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0247_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0247.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0247 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0247 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0247 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0247 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0247 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0247 lpqOrder10Cert0247_semantic_valid) s

theorem lpqOrder10Cert0247_real_primal_bound (x : Fin lpqOrder10Cert0247.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0247 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0247 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0247 lpqOrder10Cert0247_valid x h

def lpqOrder10Cert0248 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 776,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 4, 3, 1, 3, 2, 4, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 1, 3, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 0, 7, 7, 2, 9, 9, 8, 9, 2, 0, 2, 8, 8, 9, 3, 8, 8, 9, 0, 3, 3, 8, 8, 9, 8, 4, 8, 9, 0, 4, 4, 8, 8, 7, 8, 8, 5, 9, 0, 5, 0, 9, 7, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 7, 8, 8, 8, 9, 0, 8, 0, 9, 7, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(1, 6), (2, 5), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0248_valid : lpqSparseCertificateCheck lpqOrder10Cert0248 = true := by
  decide +kernel

theorem lpqOrder10Cert0248_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0248 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0248_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0248.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0248 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0248 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0248 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0248 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0248 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0248 lpqOrder10Cert0248_semantic_valid) s

theorem lpqOrder10Cert0248_real_primal_bound (x : Fin lpqOrder10Cert0248.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0248 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0248 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0248 lpqOrder10Cert0248_valid x h

def lpqOrder10Cert0249 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 777,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 1, 7, 7, 2, 9, 9, 8, 9, 2, 0, 2, 8, 8, 9, 3, 8, 8, 9, 0, 3, 3, 8, 8, 9, 8, 4, 8, 9, 0, 4, 4, 8, 8, 7, 8, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 7, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(2, 5), (5, 6)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0249_valid : lpqSparseCertificateCheck lpqOrder10Cert0249 = true := by
  decide +kernel

theorem lpqOrder10Cert0249_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0249 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0249_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0249.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0249 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0249 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0249 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0249 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0249 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0249 lpqOrder10Cert0249_semantic_valid) s

theorem lpqOrder10Cert0249_real_primal_bound (x : Fin lpqOrder10Cert0249.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0249 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0249 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0249 lpqOrder10Cert0249_valid x h

def lpqOrder10Cert0250 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 778,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 1, 7, 7, 2, 8, 8, 8, 9, 2, 0, 0, 8, 8, 7, 3, 8, 8, 9, 0, 3, 3, 8, 8, 7, 8, 4, 8, 9, 0, 4, 4, 8, 8, 7, 8, 8, 5, 9, 0, 5, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 7, 8, 8, 8, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0250_valid : lpqSparseCertificateCheck lpqOrder10Cert0250 = true := by
  decide +kernel

theorem lpqOrder10Cert0250_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0250 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0250_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0250.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0250 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0250 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0250 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0250 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0250 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0250 lpqOrder10Cert0250_semantic_valid) s

theorem lpqOrder10Cert0250_real_primal_bound (x : Fin lpqOrder10Cert0250.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0250 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0250 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0250 lpqOrder10Cert0250_valid x h

def lpqOrder10Cert0251 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 779,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 0, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 8, 9, 0, 3, 3, 8, 8, 9, 8, 4, 8, 9, 0, 4, 4, 8, 8, 9, 8, 8, 5, 9, 0, 5, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 7, 8, 8, 8, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0251_valid : lpqSparseCertificateCheck lpqOrder10Cert0251 = true := by
  decide +kernel

theorem lpqOrder10Cert0251_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0251 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0251_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0251.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0251 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0251 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0251 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0251 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0251 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0251 lpqOrder10Cert0251_semantic_valid) s

theorem lpqOrder10Cert0251_real_primal_bound (x : Fin lpqOrder10Cert0251.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0251 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0251 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0251 lpqOrder10Cert0251_valid x h

def lpqOrder10Cert0252 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 780,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 8, 9, 0, 3, 3, 8, 8, 9, 8, 4, 8, 9, 0, 4, 4, 8, 8, 9, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 7, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0252_valid : lpqSparseCertificateCheck lpqOrder10Cert0252 = true := by
  decide +kernel

theorem lpqOrder10Cert0252_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0252 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0252_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0252.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0252 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0252 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0252 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0252 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0252 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0252 lpqOrder10Cert0252_semantic_valid) s

theorem lpqOrder10Cert0252_real_primal_bound (x : Fin lpqOrder10Cert0252.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0252 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0252 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0252 lpqOrder10Cert0252_valid x h

def lpqOrder10Cert0253 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 782,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 4, 3, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 1, 7, 7, 2, 8, 8, 8, 9, 2, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 0, 9, 9, 9, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 8, 9, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0253_valid : lpqSparseCertificateCheck lpqOrder10Cert0253 = true := by
  decide +kernel

theorem lpqOrder10Cert0253_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0253 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0253_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0253.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0253 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0253 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0253 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0253 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0253 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0253 lpqOrder10Cert0253_semantic_valid) s

theorem lpqOrder10Cert0253_real_primal_bound (x : Fin lpqOrder10Cert0253.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0253 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0253 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0253 lpqOrder10Cert0253_valid x h

def lpqOrder10Cert0254 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 783,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 1, 7, 7, 2, 8, 8, 8, 9, 2, 2, 2, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0254_valid : lpqSparseCertificateCheck lpqOrder10Cert0254 = true := by
  decide +kernel

theorem lpqOrder10Cert0254_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0254 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0254_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0254.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0254 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0254 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0254 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0254 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0254 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0254 lpqOrder10Cert0254_semantic_valid) s

theorem lpqOrder10Cert0254_real_primal_bound (x : Fin lpqOrder10Cert0254.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0254 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0254 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0254 lpqOrder10Cert0254_valid x h

def lpqOrder10Cert0255 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 784,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 4, 1, 1, 3, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 4, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 4, 4, 4, 2, 0, 2, 2, 5, 3, 1, 4, 4, 4, 2, 2, 0, 2, 5, 3, 1, 4, 4, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 3, 3, 3, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 3, 7, 1, 7, 8, 9, 9, 9, 1, 1, 3, 7, 7, 2, 8, 9, 9, 9, 2, 2, 3, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 8, 8, 8, 9, 4, 9, 9, 0, 3, 4, 8, 8, 8, 9, 9, 5, 9, 0, 3, 5, 8, 8, 8, 9, 9, 9, 6, 0, 3, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 3, 8, 8, 8, 8, 9, 9, 9, 0, 8, 3, 8, 8, 8, 9, 9, 9, 9, 0, 3, 9],
  demands := [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0255_valid : lpqSparseCertificateCheck lpqOrder10Cert0255 = true := by
  decide +kernel

theorem lpqOrder10Cert0255_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0255 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0255_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0255.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0255 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0255 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0255 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0255 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0255 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0255 lpqOrder10Cert0255_semantic_valid) s

theorem lpqOrder10Cert0255_real_primal_bound (x : Fin lpqOrder10Cert0255.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0255 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0255 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0255 lpqOrder10Cert0255_valid x h

def lpqOrder10Cert0256 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 785,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 4, 4, 6, 6, 1, 3, 5, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 4, 4, 6, 2, 2, 0, 2, 5, 3, 1, 4, 4, 6, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 5, 5, 0, 2, 4, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 3, 3, 5, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 3, 7, 1, 7, 8, 8, 9, 9, 1, 1, 3, 7, 7, 2, 8, 8, 9, 9, 2, 0, 3, 8, 8, 7, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 4, 8, 8, 7, 9, 9, 5, 9, 0, 3, 5, 8, 8, 7, 9, 9, 9, 6, 0, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 3, 8, 8, 7, 8, 8, 9, 9, 0, 8, 3, 8, 8, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (316, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0256_valid : lpqSparseCertificateCheck lpqOrder10Cert0256 = true := by
  decide +kernel

theorem lpqOrder10Cert0256_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0256 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0256_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0256.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0256 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0256 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0256 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0256 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0256 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0256 lpqOrder10Cert0256_semantic_valid) s

theorem lpqOrder10Cert0256_real_primal_bound (x : Fin lpqOrder10Cert0256.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0256 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0256 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0256 lpqOrder10Cert0256_valid x h

def lpqOrder10Cert0257 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 786,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 4, 4, 2, 2, 0, 2, 5, 3, 1, 4, 4, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 5, 5, 0, 2, 4, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 3, 3, 3, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 3, 7, 1, 7, 8, 8, 9, 9, 1, 1, 3, 7, 7, 2, 8, 8, 9, 9, 2, 2, 3, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 8, 8, 8, 9, 9, 5, 9, 0, 3, 5, 8, 8, 8, 9, 9, 9, 6, 0, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 3, 8, 8, 8, 8, 8, 9, 9, 0, 8, 3, 8, 8, 8, 9, 9, 9, 9, 0, 3, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(304, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0257_valid : lpqSparseCertificateCheck lpqOrder10Cert0257 = true := by
  decide +kernel

theorem lpqOrder10Cert0257_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0257 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0257_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0257.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0257 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0257 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0257 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0257 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0257 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0257 lpqOrder10Cert0257_semantic_valid) s

theorem lpqOrder10Cert0257_real_primal_bound (x : Fin lpqOrder10Cert0257.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0257 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0257 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0257 lpqOrder10Cert0257_valid x h

def lpqOrder10Cert0258 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 787,
  edges := [(0, 7), (0, 8), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 4, 4, 4, 6, 1, 3, 5, 2, 2, 0, 4, 4, 4, 6, 1, 3, 5, 2, 4, 4, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 2, 3, 1, 1, 4, 6, 6, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 3, 5, 0, 2, 4, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 3, 5, 5, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 3, 7, 1, 7, 8, 8, 8, 9, 1, 0, 3, 7, 7, 2, 8, 8, 8, 9, 2, 0, 3, 8, 7, 7, 3, 8, 8, 9, 0, 3, 3, 8, 7, 7, 8, 4, 8, 9, 0, 4, 4, 8, 7, 7, 8, 8, 5, 9, 0, 5, 5, 8, 7, 7, 9, 9, 9, 6, 0, 3, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 3, 8, 7, 7, 8, 8, 8, 9, 0, 8, 3, 8, 7, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 49, 25],
  dualCuts := [(444, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0258_valid : lpqSparseCertificateCheck lpqOrder10Cert0258 = true := by
  decide +kernel

theorem lpqOrder10Cert0258_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0258 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0258_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0258.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0258 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0258 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0258 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0258 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0258 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0258 lpqOrder10Cert0258_semantic_valid) s

theorem lpqOrder10Cert0258_real_primal_bound (x : Fin lpqOrder10Cert0258.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0258 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0258 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0258 lpqOrder10Cert0258_valid x h

def lpqOrder10Cert0259 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 788,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 4, 4, 4, 6, 1, 3, 5, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 4, 4, 6, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 3, 5, 0, 2, 4, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 3, 3, 5, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 3, 7, 1, 7, 8, 8, 8, 9, 1, 1, 3, 7, 7, 2, 8, 8, 8, 9, 2, 0, 3, 8, 8, 7, 3, 8, 8, 9, 0, 3, 3, 8, 8, 7, 8, 4, 8, 9, 0, 4, 4, 8, 8, 7, 8, 8, 5, 9, 0, 5, 5, 8, 8, 7, 9, 9, 9, 6, 0, 3, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 3, 8, 8, 7, 8, 8, 8, 9, 0, 8, 3, 8, 8, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(0, 6), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0259_valid : lpqSparseCertificateCheck lpqOrder10Cert0259 = true := by
  decide +kernel

theorem lpqOrder10Cert0259_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0259 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0259_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0259.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0259 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0259 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0259 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0259 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0259 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0259 lpqOrder10Cert0259_semantic_valid) s

theorem lpqOrder10Cert0259_real_primal_bound (x : Fin lpqOrder10Cert0259.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0259 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0259 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0259 lpqOrder10Cert0259_valid x h

def lpqOrder10Cert0260 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 789,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 4, 4, 4, 2, 2, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 3, 5, 0, 2, 4, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 3, 3, 3, 1, 1, 1, 1, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 3, 7, 1, 7, 8, 8, 8, 9, 1, 1, 3, 7, 7, 2, 8, 8, 8, 9, 2, 2, 3, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 8, 8, 8, 9, 9, 9, 6, 0, 3, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 3, 8, 8, 8, 8, 8, 8, 9, 0, 8, 3, 8, 8, 8, 9, 9, 9, 9, 0, 3, 9],
  demands := [(0, 6), (1, 6), (2, 6), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0260_valid : lpqSparseCertificateCheck lpqOrder10Cert0260 = true := by
  decide +kernel

theorem lpqOrder10Cert0260_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0260 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0260_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0260.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0260 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0260 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0260 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0260 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0260 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0260 lpqOrder10Cert0260_semantic_valid) s

theorem lpqOrder10Cert0260_real_primal_bound (x : Fin lpqOrder10Cert0260.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0260 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0260 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0260 lpqOrder10Cert0260_valid x h

def lpqOrder10Cert0261 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 791,
  edges := [(0, 7), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 4, 4, 4, 4, 1, 5, 3, 2, 2, 0, 4, 4, 4, 4, 1, 5, 3, 2, 4, 4, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 2, 3, 1, 1, 2, 4, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 3, 5, 5, 1, 1, 1, 1, 4, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 3, 0, 7, 1, 7, 9, 9, 9, 9, 1, 3, 0, 7, 7, 2, 9, 9, 9, 9, 2, 3, 0, 9, 7, 7, 3, 8, 8, 8, 0, 3, 3, 9, 7, 7, 8, 4, 8, 8, 0, 4, 4, 9, 7, 7, 8, 8, 5, 8, 0, 5, 5, 9, 7, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 9, 9, 9, 9, 7, 3, 0, 9, 7, 7, 8, 8, 8, 8, 0, 8, 3, 9, 7, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0261_valid : lpqSparseCertificateCheck lpqOrder10Cert0261 = true := by
  decide +kernel

theorem lpqOrder10Cert0261_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0261 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0261_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0261.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0261 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0261 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0261 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0261 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0261 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0261 lpqOrder10Cert0261_semantic_valid) s

theorem lpqOrder10Cert0261_real_primal_bound (x : Fin lpqOrder10Cert0261.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0261 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0261 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0261 lpqOrder10Cert0261_valid x h

def lpqOrder10Cert0262 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 792,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 5, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 3, 3, 5, 1, 1, 1, 1, 4, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 3, 0, 7, 1, 7, 9, 9, 9, 9, 1, 3, 1, 7, 7, 2, 9, 9, 9, 9, 2, 3, 0, 9, 9, 7, 3, 8, 8, 8, 0, 3, 3, 9, 9, 7, 8, 4, 8, 8, 0, 4, 4, 9, 9, 7, 8, 8, 5, 8, 0, 5, 5, 9, 9, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 9, 9, 9, 9, 7, 3, 0, 9, 9, 7, 8, 8, 8, 8, 0, 8, 3, 9, 9, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0262_valid : lpqSparseCertificateCheck lpqOrder10Cert0262 = true := by
  decide +kernel

theorem lpqOrder10Cert0262_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0262 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0262_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0262.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0262 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0262 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0262 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0262 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0262 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0262 lpqOrder10Cert0262_semantic_valid) s

theorem lpqOrder10Cert0262_real_primal_bound (x : Fin lpqOrder10Cert0262.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0262 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0262 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0262 lpqOrder10Cert0262_valid x h

def lpqOrder10Cert0263 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 793,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 3, 3, 3, 1, 1, 1, 1, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 3, 0, 7, 1, 7, 9, 9, 9, 9, 1, 3, 1, 7, 7, 2, 9, 9, 9, 9, 2, 3, 2, 9, 9, 9, 3, 8, 8, 8, 0, 3, 3, 9, 9, 9, 8, 4, 8, 8, 0, 4, 4, 9, 9, 9, 8, 8, 5, 8, 0, 5, 5, 9, 9, 9, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 9, 9, 9, 9, 7, 3, 0, 9, 9, 9, 8, 8, 8, 8, 0, 8, 3, 9, 9, 9, 9, 9, 9, 9, 0, 3, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0263_valid : lpqSparseCertificateCheck lpqOrder10Cert0263 = true := by
  decide +kernel

theorem lpqOrder10Cert0263_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0263 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0263_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0263.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0263 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0263 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0263 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0263 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0263 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0263 lpqOrder10Cert0263_semantic_valid) s

theorem lpqOrder10Cert0263_real_primal_bound (x : Fin lpqOrder10Cert0263.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0263 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0263 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0263 lpqOrder10Cert0263_valid x h

def lpqOrder10Cert0264 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 794,
  edges := [(0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 4, 2, 2, 0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 4, 4, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 3, 7, 7, 1, 7, 9, 9, 9, 9, 1, 3, 7, 7, 7, 2, 9, 9, 9, 9, 2, 3, 7, 7, 7, 7, 3, 8, 8, 8, 9, 3, 3, 7, 7, 7, 8, 4, 8, 8, 9, 4, 4, 7, 7, 7, 8, 8, 5, 8, 9, 5, 5, 7, 7, 7, 8, 8, 8, 6, 9, 6, 6, 7, 7, 7, 9, 9, 9, 9, 7, 3, 7, 7, 7, 7, 8, 8, 8, 8, 9, 8, 3, 7, 7, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(0, 8), (1, 8), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(444, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0264_valid : lpqSparseCertificateCheck lpqOrder10Cert0264 = true := by
  decide +kernel

theorem lpqOrder10Cert0264_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0264 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0264_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0264.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0264 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0264 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0264 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0264 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0264 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0264 lpqOrder10Cert0264_semantic_valid) s

theorem lpqOrder10Cert0264_real_primal_bound (x : Fin lpqOrder10Cert0264.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0264 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0264 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0264 lpqOrder10Cert0264_valid x h

def lpqOrder10Cert0265 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 795,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 2, 3, 3, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 0, 7, 7, 2, 8, 8, 9, 9, 2, 2, 0, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 7, 7, 9, 9, 5, 9, 0, 0, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0265_valid : lpqSparseCertificateCheck lpqOrder10Cert0265 = true := by
  decide +kernel

theorem lpqOrder10Cert0265_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0265 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0265_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0265.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0265 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0265 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0265 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0265 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0265 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0265 lpqOrder10Cert0265_semantic_valid) s

theorem lpqOrder10Cert0265_real_primal_bound (x : Fin lpqOrder10Cert0265.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0265 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0265 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0265 lpqOrder10Cert0265_valid x h

def lpqOrder10Cert0266 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 796,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 0, 7, 7, 2, 8, 8, 8, 9, 2, 0, 0, 8, 8, 7, 3, 8, 8, 9, 0, 3, 3, 8, 8, 7, 8, 4, 8, 9, 0, 4, 4, 8, 8, 7, 8, 8, 5, 9, 0, 5, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 7, 8, 8, 8, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0266_valid : lpqSparseCertificateCheck lpqOrder10Cert0266 = true := by
  decide +kernel

theorem lpqOrder10Cert0266_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0266 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0266_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0266.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0266 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0266 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0266 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0266 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0266 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0266 lpqOrder10Cert0266_semantic_valid) s

theorem lpqOrder10Cert0266_real_primal_bound (x : Fin lpqOrder10Cert0266.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0266 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0266 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0266 lpqOrder10Cert0266_valid x h

def lpqOrder10Cert0267 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 797,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 4, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 3, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 2, 7, 1, 7, 8, 8, 8, 9, 1, 1, 2, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 8, 9, 0, 3, 3, 8, 8, 9, 8, 4, 8, 9, 0, 4, 4, 8, 8, 9, 8, 8, 5, 9, 0, 5, 5, 7, 7, 9, 9, 9, 9, 6, 2, 3, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 2, 8, 8, 7, 8, 8, 8, 9, 0, 8, 3, 7, 7, 9, 9, 9, 9, 9, 2, 3, 9],
  demands := [(0, 6), (1, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0267_valid : lpqSparseCertificateCheck lpqOrder10Cert0267 = true := by
  decide +kernel

theorem lpqOrder10Cert0267_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0267 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0267_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0267.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0267 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0267 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0267 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0267 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0267 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0267 lpqOrder10Cert0267_semantic_valid) s

theorem lpqOrder10Cert0267_real_primal_bound (x : Fin lpqOrder10Cert0267.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0267 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0267 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0267 lpqOrder10Cert0267_valid x h

def lpqOrder10Cert0268 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 798,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 0, 7, 7, 2, 8, 8, 8, 9, 2, 2, 0, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 6), (2, 6)],
  weights := [25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0268_valid : lpqSparseCertificateCheck lpqOrder10Cert0268 = true := by
  decide +kernel

theorem lpqOrder10Cert0268_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0268 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0268_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0268.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0268 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0268 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0268 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0268 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0268 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0268 lpqOrder10Cert0268_semantic_valid) s

theorem lpqOrder10Cert0268_real_primal_bound (x : Fin lpqOrder10Cert0268.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0268 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0268 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0268 lpqOrder10Cert0268_valid x h

def lpqOrder10Cert0269 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 799,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 4, 4, 1, 3, 3, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 4, 4, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 2, 3, 1, 1, 2, 4, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 1, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 0, 7, 1, 7, 8, 8, 8, 8, 1, 0, 0, 7, 7, 2, 8, 8, 8, 8, 2, 0, 0, 8, 7, 7, 3, 8, 8, 8, 0, 3, 3, 8, 7, 7, 8, 4, 8, 8, 0, 4, 4, 8, 7, 7, 8, 8, 5, 8, 0, 5, 5, 8, 7, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 0, 8, 7, 7, 8, 8, 8, 8, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0269_valid : lpqSparseCertificateCheck lpqOrder10Cert0269 = true := by
  decide +kernel

theorem lpqOrder10Cert0269_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0269 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0269_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0269.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0269 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0269 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0269 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0269 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0269 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0269 lpqOrder10Cert0269_semantic_valid) s

theorem lpqOrder10Cert0269_real_primal_bound (x : Fin lpqOrder10Cert0269.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0269 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0269 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0269 lpqOrder10Cert0269_valid x h

def lpqOrder10Cert0270 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 800,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 1, 2, 0, 2, 3, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 1, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 8, 8, 2, 0, 1, 8, 9, 7, 3, 8, 8, 8, 0, 3, 3, 8, 9, 7, 8, 4, 8, 8, 0, 4, 4, 8, 9, 7, 8, 8, 5, 8, 0, 5, 5, 8, 9, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 1, 8, 7, 7, 8, 8, 8, 8, 0, 8, 3, 7, 9, 7, 9, 9, 9, 9, 1, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0270_valid : lpqSparseCertificateCheck lpqOrder10Cert0270 = true := by
  decide +kernel

theorem lpqOrder10Cert0270_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0270 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0270_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0270.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0270 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0270 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0270 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0270 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0270 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0270 lpqOrder10Cert0270_semantic_valid) s

theorem lpqOrder10Cert0270_real_primal_bound (x : Fin lpqOrder10Cert0270.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0270 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0270 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0270 lpqOrder10Cert0270_valid x h

def lpqOrder10Cert0271 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 801,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 1, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 0, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 8, 8, 2, 0, 0, 8, 9, 7, 3, 8, 8, 8, 0, 3, 3, 8, 9, 7, 8, 4, 8, 8, 0, 4, 4, 8, 9, 7, 8, 8, 5, 8, 0, 5, 5, 8, 9, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 0, 8, 7, 7, 8, 8, 8, 8, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0271_valid : lpqSparseCertificateCheck lpqOrder10Cert0271 = true := by
  decide +kernel

theorem lpqOrder10Cert0271_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0271 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0271_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0271.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0271 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0271 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0271 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0271 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0271 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0271 lpqOrder10Cert0271_semantic_valid) s

theorem lpqOrder10Cert0271_real_primal_bound (x : Fin lpqOrder10Cert0271.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0271 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0271 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0271 lpqOrder10Cert0271_valid x h

def lpqOrder10Cert0272 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 802,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 1, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 1, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 9, 9, 3, 8, 8, 8, 0, 3, 3, 8, 9, 9, 8, 4, 8, 8, 0, 4, 4, 8, 9, 9, 8, 8, 5, 8, 0, 5, 5, 8, 9, 9, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 1, 8, 7, 7, 8, 8, 8, 8, 0, 8, 3, 7, 9, 9, 9, 9, 9, 9, 1, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0272_valid : lpqSparseCertificateCheck lpqOrder10Cert0272 = true := by
  decide +kernel

theorem lpqOrder10Cert0272_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0272 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0272_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0272.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0272 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0272 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0272 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0272 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0272 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0272 lpqOrder10Cert0272_semantic_valid) s

theorem lpqOrder10Cert0272_real_primal_bound (x : Fin lpqOrder10Cert0272.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0272 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0272 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0272 lpqOrder10Cert0272_valid x h

def lpqOrder10Cert0273 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 803,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 0, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 9, 9, 3, 8, 8, 8, 0, 3, 3, 8, 9, 9, 8, 4, 8, 8, 0, 4, 4, 8, 9, 9, 8, 8, 5, 8, 0, 5, 5, 8, 9, 9, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 0, 8, 7, 7, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0273_valid : lpqSparseCertificateCheck lpqOrder10Cert0273 = true := by
  decide +kernel

theorem lpqOrder10Cert0273_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0273 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0273_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0273.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0273 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0273 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0273 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0273 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0273 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0273 lpqOrder10Cert0273_semantic_valid) s

theorem lpqOrder10Cert0273_real_primal_bound (x : Fin lpqOrder10Cert0273.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0273 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0273 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0273 lpqOrder10Cert0273_valid x h

def lpqOrder10Cert0274 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 804,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 1, 1, 7, 7, 2, 8, 8, 8, 9, 2, 2, 0, 8, 8, 8, 3, 8, 8, 9, 0, 3, 3, 8, 8, 8, 8, 4, 8, 9, 0, 4, 4, 8, 8, 8, 8, 8, 5, 9, 0, 5, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 8, 8, 8, 8, 8, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0274_valid : lpqSparseCertificateCheck lpqOrder10Cert0274 = true := by
  decide +kernel

theorem lpqOrder10Cert0274_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0274 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0274_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0274.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0274 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0274 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0274 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0274 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0274 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0274 lpqOrder10Cert0274_semantic_valid) s

theorem lpqOrder10Cert0274_real_primal_bound (x : Fin lpqOrder10Cert0274.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0274 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0274 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0274 lpqOrder10Cert0274_valid x h

def lpqOrder10Cert0275 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 805,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 1, 1, 2, 2, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 1, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 0, 7, 1, 7, 8, 8, 8, 8, 1, 1, 1, 7, 7, 2, 8, 8, 8, 8, 2, 0, 0, 8, 8, 7, 3, 8, 8, 8, 0, 3, 3, 8, 8, 7, 8, 4, 8, 8, 0, 4, 4, 8, 8, 7, 8, 8, 5, 8, 0, 5, 5, 8, 8, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 0, 8, 8, 7, 8, 8, 8, 8, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0275_valid : lpqSparseCertificateCheck lpqOrder10Cert0275 = true := by
  decide +kernel

theorem lpqOrder10Cert0275_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0275 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0275_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0275.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0275 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0275 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0275 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0275 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0275 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0275 lpqOrder10Cert0275_semantic_valid) s

theorem lpqOrder10Cert0275_real_primal_bound (x : Fin lpqOrder10Cert0275.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0275 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0275 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0275 lpqOrder10Cert0275_valid x h

def lpqOrder10Cert0276 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 806,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 1, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 0, 7, 1, 7, 8, 8, 8, 8, 1, 1, 0, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 8, 8, 0, 3, 3, 8, 8, 9, 8, 4, 8, 8, 0, 4, 4, 8, 8, 9, 8, 8, 5, 8, 0, 5, 5, 8, 8, 9, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 0, 8, 8, 7, 8, 8, 8, 8, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0276_valid : lpqSparseCertificateCheck lpqOrder10Cert0276 = true := by
  decide +kernel

theorem lpqOrder10Cert0276_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0276 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0276_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0276.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0276 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0276 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0276 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0276 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0276 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0276 lpqOrder10Cert0276_semantic_valid) s

theorem lpqOrder10Cert0276_real_primal_bound (x : Fin lpqOrder10Cert0276.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0276 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0276 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0276 lpqOrder10Cert0276_valid x h

def lpqOrder10Cert0277 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 807,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 0, 7, 1, 7, 8, 8, 8, 8, 1, 1, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 8, 8, 0, 3, 3, 8, 8, 9, 8, 4, 8, 8, 0, 4, 4, 8, 8, 9, 8, 8, 5, 8, 0, 5, 5, 8, 8, 9, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 0, 8, 8, 7, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0277_valid : lpqSparseCertificateCheck lpqOrder10Cert0277 = true := by
  decide +kernel

theorem lpqOrder10Cert0277_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0277 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0277_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0277.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0277 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0277 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0277 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0277 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0277 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0277 lpqOrder10Cert0277_semantic_valid) s

theorem lpqOrder10Cert0277_real_primal_bound (x : Fin lpqOrder10Cert0277.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0277 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0277 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0277 lpqOrder10Cert0277_valid x h

def lpqOrder10Cert0278 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 808,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 1, 1, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 0, 0, 7, 1, 7, 8, 8, 8, 8, 1, 1, 1, 7, 7, 2, 8, 8, 8, 8, 2, 2, 2, 8, 8, 8, 3, 8, 8, 8, 0, 3, 3, 8, 8, 8, 8, 4, 8, 8, 0, 4, 4, 8, 8, 8, 8, 8, 5, 8, 0, 5, 5, 8, 8, 8, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 0, 0, 8, 8, 8, 8, 8, 8, 8, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0278_valid : lpqSparseCertificateCheck lpqOrder10Cert0278 = true := by
  decide +kernel

theorem lpqOrder10Cert0278_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0278 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0278_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0278.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0278 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0278 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0278 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0278 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0278 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0278 lpqOrder10Cert0278_semantic_valid) s

theorem lpqOrder10Cert0278_real_primal_bound (x : Fin lpqOrder10Cert0278.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0278 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0278 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0278 lpqOrder10Cert0278_valid x h

def lpqOrder10Cert0279 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 815,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 7, 7, 1, 7, 8, 9, 9, 9, 1, 1, 7, 7, 7, 2, 8, 9, 9, 9, 2, 2, 7, 8, 8, 8, 3, 9, 9, 9, 0, 3, 8, 7, 7, 7, 8, 4, 9, 9, 9, 9, 4, 7, 7, 7, 8, 9, 5, 9, 9, 9, 5, 7, 7, 7, 8, 9, 9, 6, 9, 9, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 0, 8, 8, 7, 7, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0279_valid : lpqSparseCertificateCheck lpqOrder10Cert0279 = true := by
  decide +kernel

theorem lpqOrder10Cert0279_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0279 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0279_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0279.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0279 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0279 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0279 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0279 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0279 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0279 lpqOrder10Cert0279_semantic_valid) s

theorem lpqOrder10Cert0279_real_primal_bound (x : Fin lpqOrder10Cert0279.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0279 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0279 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0279 lpqOrder10Cert0279_valid x h

def lpqOrder10Cert0280 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 827,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 4, 4, 4, 1, 1, 3, 2, 2, 2, 0, 4, 4, 4, 1, 1, 3, 2, 2, 4, 4, 0, 2, 2, 3, 3, 1, 2, 2, 4, 4, 2, 0, 2, 3, 3, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 9, 0, 0, 0, 7, 1, 7, 7, 9, 9, 9, 1, 1, 1, 7, 7, 2, 7, 9, 9, 9, 2, 2, 0, 7, 7, 7, 3, 9, 9, 9, 3, 3, 0, 9, 9, 7, 7, 4, 9, 9, 0, 0, 4, 9, 9, 7, 7, 9, 5, 9, 0, 0, 5, 9, 9, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0280_valid : lpqSparseCertificateCheck lpqOrder10Cert0280 = true := by
  decide +kernel

theorem lpqOrder10Cert0280_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0280 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0280_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0280.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0280 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0280 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0280 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0280 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0280 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0280 lpqOrder10Cert0280_semantic_valid) s

theorem lpqOrder10Cert0280_real_primal_bound (x : Fin lpqOrder10Cert0280.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0280 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0280 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0280 lpqOrder10Cert0280_valid x h

def lpqOrder10Cert0281 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 828,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 4, 4, 4, 1, 1, 3, 2, 2, 2, 4, 0, 2, 2, 3, 3, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 9, 0, 0, 0, 7, 1, 7, 7, 9, 9, 9, 1, 1, 1, 7, 7, 2, 7, 9, 9, 9, 2, 2, 2, 7, 7, 7, 3, 9, 9, 9, 3, 3, 0, 9, 9, 9, 7, 4, 9, 9, 0, 0, 4, 9, 9, 9, 7, 9, 5, 9, 0, 0, 5, 9, 9, 9, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 7, 9, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0281_valid : lpqSparseCertificateCheck lpqOrder10Cert0281 = true := by
  decide +kernel

theorem lpqOrder10Cert0281_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0281 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0281_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0281.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0281 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0281 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0281 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0281 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0281 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0281 lpqOrder10Cert0281_semantic_valid) s

theorem lpqOrder10Cert0281_real_primal_bound (x : Fin lpqOrder10Cert0281.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0281 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0281 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0281 lpqOrder10Cert0281_valid x h

def lpqOrder10Cert0282 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 829,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 9, 0, 0, 0, 7, 1, 7, 7, 9, 9, 9, 1, 1, 1, 7, 7, 2, 7, 9, 9, 9, 2, 2, 2, 7, 7, 7, 3, 9, 9, 9, 3, 3, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0282_valid : lpqSparseCertificateCheck lpqOrder10Cert0282 = true := by
  decide +kernel

theorem lpqOrder10Cert0282_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0282 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0282_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0282.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0282 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0282 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0282 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0282 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0282 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0282 lpqOrder10Cert0282_semantic_valid) s

theorem lpqOrder10Cert0282_real_primal_bound (x : Fin lpqOrder10Cert0282.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0282 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0282 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0282 lpqOrder10Cert0282_valid x h

def lpqOrder10Cert0283 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 830,
  edges := [(0, 7), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 8, 0, 7, 7, 7, 1, 7, 8, 8, 8, 8, 1, 7, 7, 7, 7, 2, 8, 8, 8, 8, 2, 7, 7, 7, 7, 7, 3, 8, 8, 8, 8, 3, 3, 7, 7, 7, 8, 4, 8, 8, 8, 4, 4, 7, 7, 7, 8, 8, 5, 8, 8, 5, 5, 7, 7, 7, 8, 8, 8, 6, 8, 6, 6, 7, 7, 7, 8, 8, 8, 8, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 3, 7, 7, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0283_valid : lpqSparseCertificateCheck lpqOrder10Cert0283 = true := by
  decide +kernel

theorem lpqOrder10Cert0283_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0283 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0283_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0283.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0283 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0283 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0283 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0283 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0283 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0283 lpqOrder10Cert0283_semantic_valid) s

theorem lpqOrder10Cert0283_real_primal_bound (x : Fin lpqOrder10Cert0283.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0283 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0283 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0283 lpqOrder10Cert0283_valid x h

def lpqOrder10Cert0284 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 839,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 4, 4, 3, 1, 3, 2, 2, 4, 4, 4, 0, 2, 3, 3, 1, 2, 2, 4, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 1, 1, 3, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 0, 7, 7, 7, 3, 8, 9, 9, 3, 0, 0, 8, 8, 8, 7, 4, 9, 9, 0, 4, 0, 9, 9, 7, 7, 8, 5, 9, 0, 0, 5, 9, 9, 7, 7, 8, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 7, 8, 9, 9, 0, 8, 0, 9, 9, 7, 7, 8, 9, 9, 0, 0, 9],
  demands := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0284_valid : lpqSparseCertificateCheck lpqOrder10Cert0284 = true := by
  decide +kernel

theorem lpqOrder10Cert0284_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0284 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0284_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0284.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0284 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0284 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0284 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0284 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0284 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0284 lpqOrder10Cert0284_semantic_valid) s

theorem lpqOrder10Cert0284_real_primal_bound (x : Fin lpqOrder10Cert0284.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0284 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0284 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0284 lpqOrder10Cert0284_valid x h

def lpqOrder10Cert0285 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 840,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 4, 4, 4, 1, 3, 3, 2, 2, 2, 4, 0, 4, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 2, 7, 7, 7, 3, 8, 9, 9, 3, 0, 0, 8, 8, 8, 7, 4, 9, 9, 0, 4, 0, 9, 9, 9, 7, 8, 5, 9, 0, 0, 5, 9, 9, 9, 7, 8, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 7, 8, 9, 9, 0, 8, 0, 9, 9, 9, 7, 8, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0285_valid : lpqSparseCertificateCheck lpqOrder10Cert0285 = true := by
  decide +kernel

theorem lpqOrder10Cert0285_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0285 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0285_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0285.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0285 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0285 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0285 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0285 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0285 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0285 lpqOrder10Cert0285_semantic_valid) s

theorem lpqOrder10Cert0285_real_primal_bound (x : Fin lpqOrder10Cert0285.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0285 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0285 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0285 lpqOrder10Cert0285_valid x h

def lpqOrder10Cert0286 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 841,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 4, 2, 2, 1, 3, 1, 2, 2, 2, 4, 0, 4, 4, 3, 1, 3, 2, 2, 4, 2, 4, 0, 2, 3, 3, 1, 2, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 1, 1, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 0, 7, 7, 7, 3, 8, 9, 9, 3, 0, 3, 8, 8, 8, 7, 4, 9, 9, 0, 4, 0, 9, 9, 7, 9, 8, 5, 9, 0, 0, 5, 9, 9, 7, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 7, 8, 9, 9, 0, 8, 0, 9, 9, 7, 9, 8, 9, 9, 0, 0, 9],
  demands := [(2, 5), (2, 6), (3, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0286_valid : lpqSparseCertificateCheck lpqOrder10Cert0286 = true := by
  decide +kernel

theorem lpqOrder10Cert0286_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0286 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0286_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0286.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0286 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0286 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0286 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0286 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0286 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0286 lpqOrder10Cert0286_semantic_valid) s

theorem lpqOrder10Cert0286_real_primal_bound (x : Fin lpqOrder10Cert0286.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0286 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0286 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0286 lpqOrder10Cert0286_valid x h

def lpqOrder10Cert0287 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 842,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 4, 2, 2, 1, 3, 1, 2, 2, 2, 4, 0, 4, 4, 3, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 1, 1, 1, 3, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 9, 0, 0, 0, 7, 1, 7, 7, 8, 9, 9, 1, 1, 1, 7, 7, 2, 7, 8, 9, 9, 2, 2, 2, 7, 7, 7, 3, 8, 9, 9, 3, 0, 3, 8, 8, 8, 7, 4, 9, 9, 0, 4, 0, 9, 9, 9, 9, 8, 5, 9, 0, 0, 5, 9, 9, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 7, 8, 9, 9, 7, 0, 0, 8, 8, 8, 7, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(3, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0287_valid : lpqSparseCertificateCheck lpqOrder10Cert0287 = true := by
  decide +kernel

theorem lpqOrder10Cert0287_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0287 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0287_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0287.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0287 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0287 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0287 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0287 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0287 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0287 lpqOrder10Cert0287_semantic_valid) s

theorem lpqOrder10Cert0287_real_primal_bound (x : Fin lpqOrder10Cert0287.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0287 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0287 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0287 lpqOrder10Cert0287_valid x h

end Erdos23
