module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0432 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1246,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 4, 5, 3, 1, 3, 4, 2, 2, 0, 4, 4, 5, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 5, 5, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 7, 8, 2, 8, 9, 9, 0, 1, 2, 1, 7, 8, 8, 3, 9, 9, 0, 1, 3, 1, 9, 9, 8, 8, 4, 9, 0, 0, 1, 4, 9, 9, 8, 8, 9, 5, 0, 0, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 0, 7, 7, 8, 8, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 8, 8, 9, 9, 0, 0, 1, 9],
  demands := [(0, 2), (0, 3), (2, 4), (2, 5), (3, 4), (3, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0432_valid : lpqSparseCertificateCheck lpqOrder10Cert0432 = true := by
  decide +kernel

theorem lpqOrder10Cert0432_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0432 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0432_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0432.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0432 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0432 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0432 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0432 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0432 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0432 lpqOrder10Cert0432_semantic_valid) s

theorem lpqOrder10Cert0432_real_primal_bound (x : Fin lpqOrder10Cert0432.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0432 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0432 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0432 lpqOrder10Cert0432_valid x h

def lpqOrder10Cert0433 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1247,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 4, 2, 2, 0, 4, 4, 5, 3, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 8, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 0, 9, 8, 2, 8, 9, 9, 0, 1, 2, 2, 7, 8, 8, 3, 9, 9, 0, 1, 3, 2, 9, 7, 9, 8, 4, 9, 0, 0, 2, 4, 9, 7, 9, 8, 9, 5, 0, 0, 2, 5, 6, 7, 9, 8, 9, 9, 6, 0, 1, 0, 7, 7, 9, 8, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 9, 9, 0, 1, 8, 2, 9, 7, 9, 8, 9, 9, 0, 0, 2, 9],
  demands := [(0, 3), (1, 4), (1, 5), (3, 4), (3, 5), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(133, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0433_valid : lpqSparseCertificateCheck lpqOrder10Cert0433 = true := by
  decide +kernel

theorem lpqOrder10Cert0433_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0433 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0433_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0433.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0433 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0433 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0433 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0433 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0433 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0433 lpqOrder10Cert0433_semantic_valid) s

theorem lpqOrder10Cert0433_real_primal_bound (x : Fin lpqOrder10Cert0433.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0433 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0433 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0433 lpqOrder10Cert0433_valid x h

def lpqOrder10Cert0434 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1248,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 4, 4, 5, 3, 1, 3, 4, 2, 2, 4, 0, 2, 5, 3, 3, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 5, 5, 5, 5, 0, 2, 4, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 1, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 7, 8, 2, 8, 9, 9, 0, 1, 2, 2, 7, 8, 8, 3, 9, 9, 0, 1, 3, 1, 7, 9, 9, 8, 4, 9, 0, 1, 1, 4, 7, 9, 9, 8, 9, 5, 0, 1, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 1, 7, 7, 8, 8, 9, 9, 0, 7, 1, 1, 7, 8, 8, 8, 9, 9, 0, 1, 8, 1, 7, 9, 9, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (3, 4), (3, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (411, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0434_valid : lpqSparseCertificateCheck lpqOrder10Cert0434 = true := by
  decide +kernel

theorem lpqOrder10Cert0434_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0434 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0434_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0434.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0434 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0434 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0434 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0434 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0434 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0434 lpqOrder10Cert0434_semantic_valid) s

theorem lpqOrder10Cert0434_real_primal_bound (x : Fin lpqOrder10Cert0434.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0434 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0434 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0434 lpqOrder10Cert0434_valid x h

def lpqOrder10Cert0435 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1249,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 4, 2, 2, 0, 4, 4, 5, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 5, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 8, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 9, 8, 2, 8, 9, 9, 0, 1, 2, 2, 7, 8, 8, 3, 9, 9, 0, 1, 3, 1, 9, 9, 9, 8, 4, 9, 0, 0, 1, 4, 9, 9, 9, 8, 9, 5, 0, 0, 1, 5, 6, 7, 9, 8, 9, 9, 6, 0, 1, 0, 7, 7, 9, 8, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 9, 8, 9, 9, 0, 0, 1, 9],
  demands := [(0, 3), (3, 4), (3, 5), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0435_valid : lpqSparseCertificateCheck lpqOrder10Cert0435 = true := by
  decide +kernel

theorem lpqOrder10Cert0435_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0435 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0435_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0435.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0435 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0435 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0435 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0435 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0435 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0435 lpqOrder10Cert0435_semantic_valid) s

theorem lpqOrder10Cert0435_real_primal_bound (x : Fin lpqOrder10Cert0435.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0435 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0435 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0435 lpqOrder10Cert0435_valid x h

def lpqOrder10Cert0436 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1250,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 6, 1, 1, 3, 5, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 6, 4, 2, 2, 0, 2, 7, 5, 3, 1, 6, 4, 2, 2, 2, 0, 7, 5, 3, 1, 1, 3, 5, 5, 7, 7, 0, 2, 4, 6, 1, 1, 3, 3, 5, 5, 2, 0, 2, 4, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 5, 3, 1, 1, 1, 1, 6, 4, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 2, 7, 1, 8, 8, 9, 9, 0, 1, 1, 2, 7, 8, 2, 8, 9, 9, 0, 1, 2, 2, 7, 8, 8, 3, 9, 9, 0, 1, 3, 3, 7, 8, 9, 9, 4, 9, 0, 1, 2, 4, 7, 8, 9, 9, 9, 5, 0, 1, 2, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 2, 7, 7, 8, 8, 9, 9, 0, 7, 1, 2, 7, 8, 8, 8, 9, 9, 0, 1, 8, 2, 7, 8, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 49, 49, 25, 25, 25, 49, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0436_valid : lpqSparseCertificateCheck lpqOrder10Cert0436 = true := by
  decide +kernel

theorem lpqOrder10Cert0436_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0436 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0436_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0436.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0436 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0436 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0436 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0436 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0436 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0436 lpqOrder10Cert0436_semantic_valid) s

theorem lpqOrder10Cert0436_real_primal_bound (x : Fin lpqOrder10Cert0436.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0436 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0436 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0436 lpqOrder10Cert0436_valid x h

def lpqOrder10Cert0437 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1251,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 0, 9, 8, 2, 8, 9, 9, 0, 1, 2, 2, 9, 8, 8, 3, 9, 9, 0, 1, 3, 3, 9, 7, 9, 9, 4, 9, 0, 0, 2, 4, 9, 7, 9, 9, 9, 5, 0, 0, 2, 5, 6, 7, 9, 9, 9, 9, 6, 0, 1, 0, 7, 7, 9, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 9, 9, 0, 1, 8, 2, 9, 7, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 4), (1, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0437_valid : lpqSparseCertificateCheck lpqOrder10Cert0437 = true := by
  decide +kernel

theorem lpqOrder10Cert0437_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0437 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0437_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0437.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0437 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0437 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0437 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0437 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0437 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0437 lpqOrder10Cert0437_semantic_valid) s

theorem lpqOrder10Cert0437_real_primal_bound (x : Fin lpqOrder10Cert0437.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0437 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0437 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0437 lpqOrder10Cert0437_valid x h

def lpqOrder10Cert0438 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1252,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 5, 5, 5, 0, 2, 4, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 1, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 7, 8, 2, 8, 9, 9, 0, 1, 2, 2, 7, 8, 8, 3, 9, 9, 0, 1, 3, 3, 7, 9, 9, 9, 4, 9, 0, 1, 1, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 1, 7, 7, 8, 8, 9, 9, 0, 7, 1, 1, 7, 8, 8, 8, 9, 9, 0, 1, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0438_valid : lpqSparseCertificateCheck lpqOrder10Cert0438 = true := by
  decide +kernel

theorem lpqOrder10Cert0438_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0438 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0438_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0438.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0438 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0438 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0438 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0438 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0438 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0438 lpqOrder10Cert0438_semantic_valid) s

theorem lpqOrder10Cert0438_real_primal_bound (x : Fin lpqOrder10Cert0438.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0438 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0438 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0438 lpqOrder10Cert0438_valid x h

def lpqOrder10Cert0439 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1253,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 9, 8, 2, 8, 9, 9, 0, 1, 2, 2, 9, 8, 8, 3, 9, 9, 0, 1, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 1, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 7, 9, 9, 9, 9, 6, 0, 1, 0, 7, 7, 9, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 9, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0439_valid : lpqSparseCertificateCheck lpqOrder10Cert0439 = true := by
  decide +kernel

theorem lpqOrder10Cert0439_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0439 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0439_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0439.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0439 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0439 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0439 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0439 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0439 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0439 lpqOrder10Cert0439_semantic_valid) s

theorem lpqOrder10Cert0439_real_primal_bound (x : Fin lpqOrder10Cert0439.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0439 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0439 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0439 lpqOrder10Cert0439_valid x h

def lpqOrder10Cert0440 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1260,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 5, 5, 3, 1, 1, 4, 4, 2, 0, 2, 7, 7, 5, 3, 1, 6, 4, 2, 2, 0, 7, 7, 5, 3, 1, 6, 3, 5, 7, 7, 0, 2, 2, 4, 6, 1, 3, 5, 7, 7, 2, 0, 2, 4, 6, 1, 1, 3, 5, 5, 2, 2, 0, 2, 4, 1, 1, 1, 3, 3, 4, 4, 2, 0, 2, 3, 3, 1, 1, 1, 6, 6, 4, 2, 0, 5, 2, 4, 6, 6, 1, 1, 1, 3, 5, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 6, 7, 1, 8, 8, 9, 9, 0, 1, 1, 6, 7, 8, 2, 8, 9, 9, 0, 1, 2, 6, 7, 8, 8, 3, 9, 9, 0, 1, 3, 6, 6, 7, 8, 8, 4, 9, 9, 0, 1, 4, 6, 7, 8, 8, 9, 5, 9, 0, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 6, 7, 7, 8, 8, 9, 9, 0, 7, 1, 6, 7, 8, 8, 8, 9, 9, 0, 1, 8, 6, 6, 7, 8, 8, 9, 9, 9, 0, 1, 9],
  demands := [(0, 2), (0, 3), (1, 9), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 49, 25, 49, 25],
  dualCuts := [(199, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0440_valid : lpqSparseCertificateCheck lpqOrder10Cert0440 = true := by
  decide +kernel

theorem lpqOrder10Cert0440_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0440 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0440_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0440.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0440 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0440 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0440 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0440 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0440 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0440 lpqOrder10Cert0440_semantic_valid) s

theorem lpqOrder10Cert0440_real_primal_bound (x : Fin lpqOrder10Cert0440.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0440 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0440 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0440 lpqOrder10Cert0440_valid x h

def lpqOrder10Cert0441 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1274,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 5, 5, 5, 3, 1, 4, 4, 2, 2, 0, 5, 5, 5, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 2, 4, 1, 3, 3, 5, 5, 2, 0, 2, 2, 4, 1, 1, 3, 5, 5, 2, 2, 0, 2, 4, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 4, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 6, 7, 1, 8, 8, 9, 9, 0, 1, 1, 7, 7, 8, 2, 8, 9, 9, 0, 1, 2, 7, 7, 8, 8, 3, 9, 9, 0, 1, 3, 7, 6, 7, 8, 8, 4, 9, 9, 9, 1, 4, 6, 7, 8, 8, 9, 5, 9, 9, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 6, 7, 7, 8, 8, 9, 9, 0, 7, 1, 7, 7, 8, 8, 8, 9, 9, 0, 1, 8, 7, 6, 7, 8, 8, 9, 9, 9, 9, 1, 9],
  demands := [(0, 2), (0, 3), (2, 9), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0441_valid : lpqSparseCertificateCheck lpqOrder10Cert0441 = true := by
  decide +kernel

theorem lpqOrder10Cert0441_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0441 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0441_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0441.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0441 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0441 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0441 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0441 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0441 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0441 lpqOrder10Cert0441_semantic_valid) s

theorem lpqOrder10Cert0441_real_primal_bound (x : Fin lpqOrder10Cert0441.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0441 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0441 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0441 lpqOrder10Cert0441_valid x h

def lpqOrder10Cert0442 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1277,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 4, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 9, 6, 7, 1, 8, 8, 9, 9, 0, 1, 1, 8, 7, 8, 2, 8, 9, 9, 9, 1, 2, 8, 7, 8, 8, 3, 9, 9, 9, 1, 3, 8, 6, 8, 8, 8, 4, 9, 9, 0, 9, 4, 6, 8, 8, 8, 9, 5, 9, 0, 9, 5, 6, 7, 8, 8, 9, 9, 6, 0, 9, 6, 7, 7, 8, 8, 9, 9, 0, 7, 1, 6, 7, 8, 8, 8, 9, 9, 9, 1, 8, 8, 6, 8, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(0, 2), (0, 3), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(447, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0442_valid : lpqSparseCertificateCheck lpqOrder10Cert0442 = true := by
  decide +kernel

theorem lpqOrder10Cert0442_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0442 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0442_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0442.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0442 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0442 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0442 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0442 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0442 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0442 lpqOrder10Cert0442_semantic_valid) s

theorem lpqOrder10Cert0442_real_primal_bound (x : Fin lpqOrder10Cert0442.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0442 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0442 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0442 lpqOrder10Cert0442_valid x h

def lpqOrder10Cert0443 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1279,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 9, 6, 7, 1, 8, 8, 9, 9, 0, 1, 1, 7, 7, 8, 2, 8, 9, 9, 9, 1, 2, 8, 7, 8, 8, 3, 9, 9, 9, 1, 3, 8, 6, 7, 8, 8, 4, 9, 9, 9, 9, 4, 6, 7, 8, 8, 9, 5, 9, 9, 9, 5, 6, 7, 8, 8, 9, 9, 6, 0, 9, 6, 7, 7, 8, 8, 9, 9, 0, 7, 1, 7, 7, 8, 8, 8, 9, 9, 9, 1, 8, 8, 6, 7, 8, 8, 9, 9, 9, 9, 9, 9],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0443_valid : lpqSparseCertificateCheck lpqOrder10Cert0443 = true := by
  decide +kernel

theorem lpqOrder10Cert0443_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0443 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0443_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0443.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0443 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0443 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0443 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0443 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0443 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0443 lpqOrder10Cert0443_semantic_valid) s

theorem lpqOrder10Cert0443_real_primal_bound (x : Fin lpqOrder10Cert0443.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0443 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0443 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0443 lpqOrder10Cert0443_valid x h

def lpqOrder10Cert0444 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1281,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 9, 8, 4, 9, 0, 0, 0, 4, 9, 9, 9, 8, 9, 5, 0, 0, 0, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0444_valid : lpqSparseCertificateCheck lpqOrder10Cert0444 = true := by
  decide +kernel

theorem lpqOrder10Cert0444_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0444 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0444_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0444.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0444 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0444 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0444 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0444 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0444 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0444 lpqOrder10Cert0444_semantic_valid) s

theorem lpqOrder10Cert0444_real_primal_bound (x : Fin lpqOrder10Cert0444.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0444 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0444 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0444 lpqOrder10Cert0444_valid x h

def lpqOrder10Cert0445 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1282,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 0, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 7, 9, 9, 4, 9, 0, 0, 0, 4, 9, 7, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 7, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0445_valid : lpqSparseCertificateCheck lpqOrder10Cert0445 = true := by
  decide +kernel

theorem lpqOrder10Cert0445_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0445 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0445_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0445.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0445 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0445 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0445 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0445 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0445 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0445 lpqOrder10Cert0445_semantic_valid) s

theorem lpqOrder10Cert0445_real_primal_bound (x : Fin lpqOrder10Cert0445.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0445 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0445 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0445 lpqOrder10Cert0445_valid x h

def lpqOrder10Cert0446 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1283,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 3, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 1, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 7, 9, 9, 9, 4, 9, 0, 1, 1, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 1, 7, 7, 8, 8, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0446_valid : lpqSparseCertificateCheck lpqOrder10Cert0446 = true := by
  decide +kernel

theorem lpqOrder10Cert0446_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0446 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0446_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0446.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0446 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0446 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0446 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0446 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0446 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0446 lpqOrder10Cert0446_semantic_valid) s

theorem lpqOrder10Cert0446_real_primal_bound (x : Fin lpqOrder10Cert0446.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0446 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0446 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0446 lpqOrder10Cert0446_valid x h

def lpqOrder10Cert0447 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1284,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 0, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0447_valid : lpqSparseCertificateCheck lpqOrder10Cert0447 = true := by
  decide +kernel

theorem lpqOrder10Cert0447_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0447 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0447_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0447.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0447 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0447 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0447 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0447 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0447 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0447 lpqOrder10Cert0447_semantic_valid) s

theorem lpqOrder10Cert0447_real_primal_bound (x : Fin lpqOrder10Cert0447.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0447 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0447 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0447 lpqOrder10Cert0447_valid x h

def lpqOrder10Cert0448 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1296,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 5, 5, 3, 3, 1, 4, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 2, 4, 1, 3, 3, 5, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 6, 7, 1, 8, 8, 9, 9, 0, 1, 1, 7, 8, 8, 2, 8, 9, 9, 0, 0, 2, 6, 8, 8, 8, 3, 9, 9, 0, 0, 3, 6, 6, 7, 8, 8, 4, 9, 9, 9, 0, 4, 6, 7, 8, 8, 9, 5, 9, 9, 0, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 7, 8, 8, 9, 9, 9, 9, 0, 9],
  demands := [(2, 9), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0448_valid : lpqSparseCertificateCheck lpqOrder10Cert0448 = true := by
  decide +kernel

theorem lpqOrder10Cert0448_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0448 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0448_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0448.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0448 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0448 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0448 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0448 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0448 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0448 lpqOrder10Cert0448_semantic_valid) s

theorem lpqOrder10Cert0448_real_primal_bound (x : Fin lpqOrder10Cert0448.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0448 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0448 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0448 lpqOrder10Cert0448_valid x h

def lpqOrder10Cert0449 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1299,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 6, 7, 1, 8, 8, 9, 9, 0, 1, 1, 7, 8, 8, 2, 8, 9, 9, 0, 0, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 7, 8, 8, 4, 9, 9, 9, 9, 4, 6, 7, 8, 8, 9, 5, 9, 9, 9, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 6, 7, 7, 8, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 7, 8, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0449_valid : lpqSparseCertificateCheck lpqOrder10Cert0449 = true := by
  decide +kernel

theorem lpqOrder10Cert0449_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0449 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0449_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0449.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0449 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0449 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0449 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0449 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0449 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0449 lpqOrder10Cert0449_semantic_valid) s

theorem lpqOrder10Cert0449_real_primal_bound (x : Fin lpqOrder10Cert0449.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0449 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0449 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0449 lpqOrder10Cert0449_valid x h

def lpqOrder10Cert0450 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1307,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 6, 1, 1, 3, 5, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 4, 4, 5, 3, 1, 3, 6, 4, 2, 4, 0, 2, 7, 5, 3, 1, 6, 4, 2, 4, 2, 0, 7, 5, 3, 1, 1, 3, 5, 5, 7, 7, 0, 2, 4, 6, 1, 1, 3, 3, 5, 5, 2, 0, 2, 4, 3, 1, 1, 1, 3, 3, 4, 2, 0, 2, 5, 3, 1, 3, 1, 1, 6, 4, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 1, 2, 7, 1, 8, 8, 9, 9, 0, 1, 1, 2, 7, 8, 2, 8, 9, 9, 0, 1, 2, 2, 7, 8, 8, 3, 9, 9, 0, 1, 3, 2, 7, 8, 9, 8, 4, 9, 0, 1, 2, 4, 7, 8, 9, 8, 9, 5, 0, 1, 2, 5, 6, 7, 8, 8, 9, 9, 6, 0, 1, 2, 7, 7, 8, 8, 9, 9, 0, 7, 1, 2, 7, 8, 8, 8, 9, 9, 0, 1, 8, 2, 7, 8, 9, 8, 9, 9, 0, 1, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 49, 49, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(4, ((1 : ℚ) / (2 : ℚ))), (282, ((24 : ℚ) / (1 : ℚ))), (410, ((1 : ℚ) / (2 : ℚ))), (414, ((1 : ℚ) / (2 : ℚ))), (479, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0450_valid : lpqSparseCertificateCheck lpqOrder10Cert0450 = true := by
  decide +kernel

theorem lpqOrder10Cert0450_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0450 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0450_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0450.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0450 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0450 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0450 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0450 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0450 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0450 lpqOrder10Cert0450_semantic_valid) s

theorem lpqOrder10Cert0450_real_primal_bound (x : Fin lpqOrder10Cert0450.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0450 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0450 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0450 lpqOrder10Cert0450_valid x h

def lpqOrder10Cert0451 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1308,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 4, 2, 4, 0, 2, 5, 5, 3, 1, 4, 4, 2, 4, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 3, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 2, 7, 1, 8, 8, 9, 9, 0, 1, 1, 2, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 2, 8, 8, 9, 8, 4, 9, 0, 0, 2, 4, 8, 8, 9, 8, 9, 5, 0, 0, 2, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 2, 7, 7, 8, 8, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 8, 8, 9, 8, 9, 9, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0451_valid : lpqSparseCertificateCheck lpqOrder10Cert0451 = true := by
  decide +kernel

theorem lpqOrder10Cert0451_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0451 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0451_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0451.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0451 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0451 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0451 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0451 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0451 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0451 lpqOrder10Cert0451_semantic_valid) s

theorem lpqOrder10Cert0451_real_primal_bound (x : Fin lpqOrder10Cert0451.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0451 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0451 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0451 lpqOrder10Cert0451_valid x h

def lpqOrder10Cert0452 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1310,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 4, 4, 6, 4, 3, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 4, 6, 2, 2, 0, 4, 5, 5, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 2, 4, 2, 1, 1, 3, 3, 5, 3, 2, 0, 4, 2, 3, 5, 1, 1, 1, 3, 4, 4, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 9, 0, 0, 2, 0, 7, 1, 9, 9, 8, 9, 0, 1, 2, 0, 9, 7, 2, 8, 8, 9, 0, 0, 2, 2, 9, 7, 8, 3, 8, 9, 0, 0, 3, 3, 9, 7, 8, 8, 4, 9, 0, 0, 4, 2, 9, 7, 9, 9, 8, 5, 0, 0, 2, 5, 6, 7, 9, 9, 8, 9, 6, 0, 2, 0, 7, 7, 9, 9, 8, 9, 0, 7, 2, 0, 9, 7, 8, 8, 8, 9, 0, 0, 8, 2, 9, 7, 9, 9, 8, 9, 0, 0, 2, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(8, ((24 : ℚ) / (1 : ℚ))), (414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0452_valid : lpqSparseCertificateCheck lpqOrder10Cert0452 = true := by
  decide +kernel

theorem lpqOrder10Cert0452_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0452 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0452_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0452.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0452 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0452 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0452 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0452 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0452 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0452 lpqOrder10Cert0452_semantic_valid) s

theorem lpqOrder10Cert0452_real_primal_bound (x : Fin lpqOrder10Cert0452.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0452 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0452 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0452 lpqOrder10Cert0452_valid x h

def lpqOrder10Cert0453 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1311,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 4, 1, 1, 5, 3, 2, 0, 2, 2, 4, 2, 3, 1, 3, 1, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 6, 4, 2, 2, 0, 4, 7, 5, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 5, 5, 7, 5, 0, 2, 6, 4, 1, 1, 3, 3, 5, 3, 2, 0, 4, 2, 5, 3, 1, 1, 1, 3, 6, 4, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 9, 0, 0, 2, 1, 7, 1, 9, 9, 8, 9, 0, 1, 2, 1, 7, 9, 2, 8, 8, 9, 0, 1, 2, 2, 7, 9, 8, 3, 8, 9, 0, 1, 3, 3, 7, 9, 8, 8, 4, 9, 0, 1, 4, 2, 7, 9, 9, 9, 8, 5, 0, 1, 2, 5, 6, 7, 9, 9, 8, 9, 6, 0, 2, 1, 7, 7, 9, 9, 8, 9, 0, 7, 2, 1, 7, 9, 8, 8, 8, 9, 0, 1, 8, 2, 7, 9, 9, 9, 8, 9, 0, 1, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 4), (4, 5), (6, 8), (6, 9), (7, 8)],
  weights := [25, 25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0453_valid : lpqSparseCertificateCheck lpqOrder10Cert0453 = true := by
  decide +kernel

theorem lpqOrder10Cert0453_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0453 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0453_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0453.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0453 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0453 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0453 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0453 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0453 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0453 lpqOrder10Cert0453_semantic_valid) s

theorem lpqOrder10Cert0453_real_primal_bound (x : Fin lpqOrder10Cert0453.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0453 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0453 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0453 lpqOrder10Cert0453_valid x h

def lpqOrder10Cert0454 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1312,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 4, 5, 5, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 2, 4, 2, 1, 1, 3, 3, 5, 3, 2, 0, 4, 2, 3, 3, 1, 1, 1, 3, 4, 4, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 9, 0, 0, 2, 0, 7, 1, 9, 9, 8, 9, 0, 1, 2, 1, 9, 9, 2, 8, 8, 9, 0, 0, 2, 2, 9, 9, 8, 3, 8, 9, 0, 0, 3, 3, 9, 9, 8, 8, 4, 9, 0, 0, 4, 2, 9, 9, 9, 9, 8, 5, 0, 0, 2, 5, 6, 7, 9, 9, 8, 9, 6, 0, 2, 0, 7, 7, 9, 9, 8, 9, 0, 7, 2, 0, 9, 9, 8, 8, 8, 9, 0, 0, 8, 2, 9, 9, 9, 9, 8, 9, 0, 0, 2, 9],
  demands := [(0, 4), (1, 4), (4, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(136, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0454_valid : lpqSparseCertificateCheck lpqOrder10Cert0454 = true := by
  decide +kernel

theorem lpqOrder10Cert0454_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0454 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0454_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0454.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0454 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0454 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0454 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0454 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0454 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0454 lpqOrder10Cert0454_semantic_valid) s

theorem lpqOrder10Cert0454_real_primal_bound (x : Fin lpqOrder10Cert0454.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0454 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0454 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0454 lpqOrder10Cert0454_valid x h

def lpqOrder10Cert0455 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1314,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 4, 4, 4, 3, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 3, 5, 1, 1, 1, 3, 4, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 2, 0, 7, 1, 9, 9, 9, 9, 0, 1, 2, 0, 9, 7, 2, 8, 8, 9, 0, 0, 2, 2, 9, 7, 8, 3, 8, 9, 0, 0, 3, 3, 9, 7, 8, 8, 4, 9, 0, 0, 4, 4, 9, 7, 9, 9, 9, 5, 0, 0, 2, 5, 6, 7, 9, 9, 9, 9, 6, 0, 2, 0, 7, 7, 9, 9, 9, 9, 0, 7, 2, 0, 9, 7, 8, 8, 8, 9, 0, 0, 8, 2, 9, 7, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0455_valid : lpqSparseCertificateCheck lpqOrder10Cert0455 = true := by
  decide +kernel

theorem lpqOrder10Cert0455_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0455 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0455_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0455.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0455 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0455 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0455 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0455 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0455 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0455 lpqOrder10Cert0455_semantic_valid) s

theorem lpqOrder10Cert0455_real_primal_bound (x : Fin lpqOrder10Cert0455.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0455 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0455 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0455 lpqOrder10Cert0455_valid x h

def lpqOrder10Cert0456 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1315,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 1, 1, 5, 3, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 5, 5, 5, 0, 2, 6, 4, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 5, 3, 1, 1, 1, 3, 6, 4, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 2, 1, 7, 1, 9, 9, 9, 9, 0, 1, 2, 1, 7, 9, 2, 8, 8, 9, 0, 1, 2, 2, 7, 9, 8, 3, 8, 9, 0, 1, 3, 3, 7, 9, 8, 8, 4, 9, 0, 1, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 2, 5, 6, 7, 9, 9, 9, 9, 6, 0, 2, 1, 7, 7, 9, 9, 9, 9, 0, 7, 2, 1, 7, 9, 8, 8, 8, 9, 0, 1, 8, 2, 7, 9, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0456_valid : lpqSparseCertificateCheck lpqOrder10Cert0456 = true := by
  decide +kernel

theorem lpqOrder10Cert0456_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0456 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0456_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0456.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0456 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0456 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0456 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0456 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0456 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0456 lpqOrder10Cert0456_semantic_valid) s

theorem lpqOrder10Cert0456_real_primal_bound (x : Fin lpqOrder10Cert0456.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0456 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0456 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0456 lpqOrder10Cert0456_valid x h

def lpqOrder10Cert0457 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1316,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 3, 3, 1, 1, 1, 3, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 2, 0, 7, 1, 9, 9, 9, 9, 0, 1, 2, 1, 9, 9, 2, 8, 8, 9, 0, 0, 2, 2, 9, 9, 8, 3, 8, 9, 0, 0, 3, 3, 9, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 2, 5, 6, 7, 9, 9, 9, 9, 6, 0, 2, 0, 7, 7, 9, 9, 9, 9, 0, 7, 2, 0, 9, 9, 8, 8, 8, 9, 0, 0, 8, 2, 9, 9, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0457_valid : lpqSparseCertificateCheck lpqOrder10Cert0457 = true := by
  decide +kernel

theorem lpqOrder10Cert0457_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0457 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0457_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0457.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0457 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0457 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0457 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0457 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0457 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0457 lpqOrder10Cert0457_semantic_valid) s

theorem lpqOrder10Cert0457_real_primal_bound (x : Fin lpqOrder10Cert0457.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0457 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0457 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0457 lpqOrder10Cert0457_valid x h

def lpqOrder10Cert0458 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1324,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 3, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 3, 1, 3, 2, 4, 4, 0, 2, 2, 3, 3, 3, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 9, 9, 9, 0, 0, 0, 0, 7, 1, 8, 9, 9, 9, 0, 1, 1, 0, 8, 8, 2, 9, 9, 9, 0, 0, 2, 0, 9, 7, 8, 3, 9, 9, 0, 0, 0, 3, 9, 7, 8, 9, 4, 9, 0, 0, 0, 4, 9, 7, 8, 9, 9, 5, 0, 0, 0, 5, 6, 7, 8, 9, 9, 9, 6, 0, 0, 0, 7, 7, 8, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 7, 8, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0458_valid : lpqSparseCertificateCheck lpqOrder10Cert0458 = true := by
  decide +kernel

theorem lpqOrder10Cert0458_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0458 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0458_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0458.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0458 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0458 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0458 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0458 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0458 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0458 lpqOrder10Cert0458_semantic_valid) s

theorem lpqOrder10Cert0458_real_primal_bound (x : Fin lpqOrder10Cert0458.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0458 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0458 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0458 lpqOrder10Cert0458_valid x h

def lpqOrder10Cert0459 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1328,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 1, 7, 1, 9, 9, 8, 9, 0, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 7, 8, 8, 4, 9, 0, 0, 4, 2, 7, 9, 9, 9, 8, 5, 0, 1, 2, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 1, 7, 7, 8, 8, 8, 9, 0, 7, 0, 1, 8, 7, 8, 8, 8, 9, 0, 0, 8, 2, 7, 9, 9, 9, 8, 9, 0, 1, 2, 9],
  demands := [(0, 5), (1, 4), (4, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (414, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0459_valid : lpqSparseCertificateCheck lpqOrder10Cert0459 = true := by
  decide +kernel

theorem lpqOrder10Cert0459_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0459 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0459_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0459.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0459 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0459 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0459 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0459 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0459 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0459 lpqOrder10Cert0459_semantic_valid) s

theorem lpqOrder10Cert0459_real_primal_bound (x : Fin lpqOrder10Cert0459.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0459 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0459 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0459 lpqOrder10Cert0459_valid x h

def lpqOrder10Cert0460 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1329,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 0, 7, 1, 9, 9, 8, 9, 0, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 7, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 7, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0460_valid : lpqSparseCertificateCheck lpqOrder10Cert0460 = true := by
  decide +kernel

theorem lpqOrder10Cert0460_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0460 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0460_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0460.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0460 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0460 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0460 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0460 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0460 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0460 lpqOrder10Cert0460_semantic_valid) s

theorem lpqOrder10Cert0460_real_primal_bound (x : Fin lpqOrder10Cert0460.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0460 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0460 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0460 lpqOrder10Cert0460_valid x h

def lpqOrder10Cert0461 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1330,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 3, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 0, 7, 1, 8, 8, 8, 9, 0, 1, 0, 0, 8, 7, 2, 8, 8, 9, 0, 0, 2, 2, 8, 7, 8, 3, 8, 9, 0, 0, 3, 3, 8, 7, 8, 8, 4, 9, 0, 0, 4, 4, 9, 7, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 7, 8, 8, 8, 9, 0, 0, 8, 0, 9, 7, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0461_valid : lpqSparseCertificateCheck lpqOrder10Cert0461 = true := by
  decide +kernel

theorem lpqOrder10Cert0461_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0461 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0461_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0461.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0461 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0461 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0461 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0461 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0461 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0461 lpqOrder10Cert0461_semantic_valid) s

theorem lpqOrder10Cert0461_real_primal_bound (x : Fin lpqOrder10Cert0461.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0461 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0461 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0461 lpqOrder10Cert0461_valid x h

def lpqOrder10Cert0462 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1331,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 1, 7, 1, 9, 9, 9, 9, 0, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 2, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 1, 7, 7, 8, 8, 8, 9, 0, 7, 0, 1, 8, 7, 8, 8, 8, 9, 0, 0, 8, 2, 7, 9, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0462_valid : lpqSparseCertificateCheck lpqOrder10Cert0462 = true := by
  decide +kernel

theorem lpqOrder10Cert0462_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0462 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0462_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0462.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0462 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0462 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0462 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0462 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0462 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0462 lpqOrder10Cert0462_semantic_valid) s

theorem lpqOrder10Cert0462_real_primal_bound (x : Fin lpqOrder10Cert0462.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0462 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0462 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0462 lpqOrder10Cert0462_valid x h

def lpqOrder10Cert0463 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1332,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 0, 7, 1, 9, 9, 9, 9, 0, 1, 0, 1, 8, 9, 2, 8, 8, 9, 0, 0, 2, 2, 8, 9, 8, 3, 8, 9, 0, 0, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 7, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0463_valid : lpqSparseCertificateCheck lpqOrder10Cert0463 = true := by
  decide +kernel

theorem lpqOrder10Cert0463_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0463 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0463_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0463.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0463 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0463 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0463 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0463 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0463 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0463 lpqOrder10Cert0463_semantic_valid) s

theorem lpqOrder10Cert0463_real_primal_bound (x : Fin lpqOrder10Cert0463.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0463 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0463 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0463 lpqOrder10Cert0463_valid x h

def lpqOrder10Cert0464 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1352,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 2, 4, 0, 2, 5, 3, 3, 1, 4, 2, 2, 4, 2, 0, 5, 3, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 1, 7, 1, 8, 8, 9, 9, 0, 1, 1, 1, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 1, 7, 9, 9, 8, 4, 9, 0, 1, 1, 4, 7, 9, 9, 8, 9, 5, 0, 1, 1, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 1, 7, 7, 8, 8, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 7, 9, 9, 8, 9, 9, 0, 1, 1, 9],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0464_valid : lpqSparseCertificateCheck lpqOrder10Cert0464 = true := by
  decide +kernel

theorem lpqOrder10Cert0464_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0464 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0464_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0464.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0464 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0464 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0464 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0464 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0464 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0464 lpqOrder10Cert0464_semantic_valid) s

theorem lpqOrder10Cert0464_real_primal_bound (x : Fin lpqOrder10Cert0464.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0464 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0464 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0464 lpqOrder10Cert0464_valid x h

def lpqOrder10Cert0465 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1353,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 4, 2, 2, 2, 4, 0, 5, 3, 3, 1, 1, 3, 5, 5, 5, 5, 0, 2, 4, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 3, 1, 1, 1, 3, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 1, 1, 7, 1, 8, 8, 8, 9, 0, 1, 1, 1, 7, 8, 2, 8, 8, 9, 0, 1, 2, 2, 7, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 1, 7, 9, 9, 9, 8, 5, 0, 1, 1, 5, 6, 7, 8, 8, 8, 9, 6, 0, 1, 1, 7, 7, 8, 8, 8, 9, 0, 7, 1, 1, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 7, 9, 9, 9, 8, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (4, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0465_valid : lpqSparseCertificateCheck lpqOrder10Cert0465 = true := by
  decide +kernel

theorem lpqOrder10Cert0465_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0465 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0465_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0465.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0465 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0465 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0465 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0465 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0465 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0465 lpqOrder10Cert0465_semantic_valid) s

theorem lpqOrder10Cert0465_real_primal_bound (x : Fin lpqOrder10Cert0465.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0465 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0465 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0465 lpqOrder10Cert0465_valid x h

def lpqOrder10Cert0466 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1354,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 4, 5, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 5, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 8, 9, 0, 0, 1, 0, 7, 1, 8, 8, 8, 9, 0, 1, 1, 1, 9, 8, 2, 8, 8, 9, 0, 1, 2, 2, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 1, 9, 9, 9, 9, 8, 5, 0, 0, 1, 5, 6, 7, 9, 9, 8, 9, 6, 0, 1, 0, 7, 7, 9, 9, 8, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (4, 5), (6, 8)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0466_valid : lpqSparseCertificateCheck lpqOrder10Cert0466 = true := by
  decide +kernel

theorem lpqOrder10Cert0466_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0466 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0466_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0466.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0466 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0466 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0466 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0466 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0466 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0466 lpqOrder10Cert0466_semantic_valid) s

theorem lpqOrder10Cert0466_real_primal_bound (x : Fin lpqOrder10Cert0466.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0466 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0466 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0466 lpqOrder10Cert0466_valid x h

def lpqOrder10Cert0467 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1355,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 8, 9, 0, 1, 1, 0, 9, 8, 2, 8, 8, 9, 0, 1, 2, 2, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 7, 9, 9, 9, 5, 0, 0, 2, 5, 6, 7, 9, 9, 9, 9, 6, 0, 1, 0, 7, 7, 9, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 9, 0, 1, 8, 2, 9, 7, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 5), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0467_valid : lpqSparseCertificateCheck lpqOrder10Cert0467 = true := by
  decide +kernel

theorem lpqOrder10Cert0467_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0467 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0467_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0467.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0467 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0467 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0467 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0467 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0467 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0467 lpqOrder10Cert0467_semantic_valid) s

theorem lpqOrder10Cert0467_real_primal_bound (x : Fin lpqOrder10Cert0467.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0467 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0467 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0467 lpqOrder10Cert0467_valid x h

def lpqOrder10Cert0468 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1356,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 3, 1, 1, 3, 5, 5, 5, 5, 0, 2, 4, 4, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 1, 1, 7, 1, 8, 8, 8, 9, 0, 1, 1, 1, 7, 8, 2, 8, 8, 9, 0, 1, 2, 2, 7, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 4, 7, 9, 9, 9, 9, 5, 0, 1, 1, 5, 6, 7, 8, 8, 8, 9, 6, 0, 1, 1, 7, 7, 8, 8, 8, 9, 0, 7, 1, 1, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 7, 9, 9, 9, 9, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(415, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0468_valid : lpqSparseCertificateCheck lpqOrder10Cert0468 = true := by
  decide +kernel

theorem lpqOrder10Cert0468_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0468 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0468_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0468.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0468 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0468 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0468 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0468 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0468 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0468 lpqOrder10Cert0468_semantic_valid) s

theorem lpqOrder10Cert0468_real_primal_bound (x : Fin lpqOrder10Cert0468.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0468 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0468 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0468 lpqOrder10Cert0468_valid x h

def lpqOrder10Cert0469 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1357,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 1, 0, 7, 1, 8, 8, 8, 9, 0, 1, 1, 1, 9, 8, 2, 8, 8, 9, 0, 1, 2, 2, 9, 8, 8, 3, 8, 9, 0, 1, 3, 3, 9, 8, 8, 8, 4, 9, 0, 1, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 7, 9, 9, 9, 9, 6, 0, 1, 0, 7, 7, 9, 9, 9, 9, 0, 7, 1, 0, 7, 8, 8, 8, 8, 9, 0, 1, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(6, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0469_valid : lpqSparseCertificateCheck lpqOrder10Cert0469 = true := by
  decide +kernel

theorem lpqOrder10Cert0469_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0469 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0469_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0469.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0469 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0469 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0469 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0469 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0469 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0469 lpqOrder10Cert0469_semantic_valid) s

theorem lpqOrder10Cert0469_real_primal_bound (x : Fin lpqOrder10Cert0469.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0469 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0469 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0469 lpqOrder10Cert0469_valid x h

def lpqOrder10Cert0470 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1373,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 0, 7, 1, 8, 8, 8, 9, 0, 1, 1, 1, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0470_valid : lpqSparseCertificateCheck lpqOrder10Cert0470 = true := by
  decide +kernel

theorem lpqOrder10Cert0470_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0470 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0470_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0470.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0470 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0470 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0470 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0470 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0470 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0470 lpqOrder10Cert0470_semantic_valid) s

theorem lpqOrder10Cert0470_real_primal_bound (x : Fin lpqOrder10Cert0470.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0470 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0470 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0470 lpqOrder10Cert0470_valid x h

def lpqOrder10Cert0471 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1374,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 0, 7, 1, 8, 8, 8, 9, 0, 1, 1, 1, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0471_valid : lpqSparseCertificateCheck lpqOrder10Cert0471 = true := by
  decide +kernel

theorem lpqOrder10Cert0471_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0471 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0471_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0471.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0471 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0471 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0471 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0471 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0471 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0471 lpqOrder10Cert0471_semantic_valid) s

theorem lpqOrder10Cert0471_real_primal_bound (x : Fin lpqOrder10Cert0471.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0471 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0471 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0471 lpqOrder10Cert0471_valid x h

def lpqOrder10Cert0472 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1381,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 4, 2, 2, 0, 2, 5, 5, 3, 1, 4, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 3, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 8, 8, 9, 9, 0, 0, 0, 2, 7, 1, 8, 8, 9, 9, 0, 1, 1, 2, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 8, 8, 9, 9, 4, 9, 0, 0, 2, 4, 8, 8, 9, 9, 9, 5, 0, 0, 2, 5, 6, 7, 8, 8, 9, 9, 6, 0, 0, 2, 7, 7, 8, 8, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 8, 8, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0472_valid : lpqSparseCertificateCheck lpqOrder10Cert0472 = true := by
  decide +kernel

theorem lpqOrder10Cert0472_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0472 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0472_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0472.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0472 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0472 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0472 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0472 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0472 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0472 lpqOrder10Cert0472_semantic_valid) s

theorem lpqOrder10Cert0472_real_primal_bound (x : Fin lpqOrder10Cert0472.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0472 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0472 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0472 lpqOrder10Cert0472_valid x h

def lpqOrder10Cert0473 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1382,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 4, 4, 6, 3, 1, 3, 5, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 6, 2, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 5, 2, 0, 2, 4, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 2, 7, 1, 8, 8, 8, 9, 0, 1, 0, 2, 8, 7, 2, 8, 8, 9, 0, 0, 2, 2, 8, 7, 8, 3, 8, 9, 0, 0, 3, 3, 8, 7, 8, 8, 4, 9, 0, 0, 4, 4, 8, 7, 9, 9, 9, 5, 0, 0, 2, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 2, 7, 7, 8, 8, 8, 9, 0, 7, 0, 2, 8, 7, 8, 8, 8, 9, 0, 0, 8, 2, 8, 7, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0473_valid : lpqSparseCertificateCheck lpqOrder10Cert0473 = true := by
  decide +kernel

theorem lpqOrder10Cert0473_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0473 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0473_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0473.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0473 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0473 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0473 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0473 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0473 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0473 lpqOrder10Cert0473_semantic_valid) s

theorem lpqOrder10Cert0473_real_primal_bound (x : Fin lpqOrder10Cert0473.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0473 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0473 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0473 lpqOrder10Cert0473_valid x h

def lpqOrder10Cert0474 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1383,
  edges := [(0, 6), (0, 7), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 6, 1, 1, 3, 5, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 6, 4, 2, 2, 2, 0, 7, 5, 3, 1, 1, 3, 5, 5, 5, 7, 0, 2, 4, 6, 1, 1, 3, 3, 3, 5, 2, 0, 2, 4, 3, 1, 1, 1, 1, 3, 4, 2, 0, 2, 5, 3, 1, 1, 1, 1, 6, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 1, 2, 7, 1, 8, 8, 8, 9, 0, 1, 1, 2, 7, 8, 2, 8, 8, 9, 0, 1, 2, 2, 7, 8, 8, 3, 8, 9, 0, 1, 3, 3, 7, 8, 8, 8, 4, 9, 0, 1, 4, 4, 7, 8, 9, 9, 9, 5, 0, 1, 2, 5, 6, 7, 8, 8, 8, 9, 6, 0, 1, 2, 7, 7, 8, 8, 8, 9, 0, 7, 1, 2, 7, 8, 8, 8, 8, 9, 0, 1, 8, 2, 7, 8, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (6, 8), (6, 9), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 49, 25],
  dualCuts := [(414, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0474_valid : lpqSparseCertificateCheck lpqOrder10Cert0474 = true := by
  decide +kernel

theorem lpqOrder10Cert0474_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0474 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0474_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0474.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0474 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0474 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0474 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0474 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0474 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0474 lpqOrder10Cert0474_semantic_valid) s

theorem lpqOrder10Cert0474_real_primal_bound (x : Fin lpqOrder10Cert0474.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0474 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0474 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0474 lpqOrder10Cert0474_valid x h

def lpqOrder10Cert0475 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1384,
  edges := [(0, 6), (0, 7), (0, 8), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 2, 7, 1, 8, 8, 8, 9, 0, 1, 1, 2, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 8, 8, 9, 9, 9, 5, 0, 0, 2, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 2, 7, 7, 8, 8, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 8, 8, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0475_valid : lpqSparseCertificateCheck lpqOrder10Cert0475 = true := by
  decide +kernel

theorem lpqOrder10Cert0475_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0475 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0475_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0475.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0475 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0475 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0475 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0475 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0475 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0475 lpqOrder10Cert0475_semantic_valid) s

theorem lpqOrder10Cert0475_real_primal_bound (x : Fin lpqOrder10Cert0475.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0475 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0475 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0475 lpqOrder10Cert0475_valid x h

def lpqOrder10Cert0476 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1386,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 4, 4, 4, 3, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 3, 5, 1, 1, 1, 1, 4, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 2, 0, 7, 1, 9, 9, 9, 9, 0, 1, 2, 0, 9, 7, 2, 8, 8, 8, 0, 0, 2, 2, 9, 7, 8, 3, 8, 8, 0, 0, 3, 3, 9, 7, 8, 8, 4, 8, 0, 0, 4, 4, 9, 7, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 9, 9, 9, 9, 6, 0, 2, 0, 7, 7, 9, 9, 9, 9, 0, 7, 2, 0, 9, 7, 8, 8, 8, 8, 0, 0, 8, 2, 9, 7, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0476_valid : lpqSparseCertificateCheck lpqOrder10Cert0476 = true := by
  decide +kernel

theorem lpqOrder10Cert0476_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0476 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0476_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0476.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0476 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0476 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0476 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0476 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0476 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0476 lpqOrder10Cert0476_semantic_valid) s

theorem lpqOrder10Cert0476_real_primal_bound (x : Fin lpqOrder10Cert0476.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0476 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0476 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0476 lpqOrder10Cert0476_valid x h

def lpqOrder10Cert0477 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1387,
  edges := [(0, 6), (0, 7), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 4, 1, 1, 5, 3, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 4, 2, 0, 2, 2, 2, 5, 3, 1, 1, 4, 2, 2, 0, 2, 2, 5, 3, 1, 1, 4, 2, 2, 2, 0, 2, 5, 3, 1, 1, 4, 2, 2, 2, 2, 0, 5, 3, 1, 1, 1, 3, 5, 5, 5, 5, 0, 2, 6, 4, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 5, 3, 1, 1, 1, 1, 6, 4, 0, 2, 3, 1, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 2, 1, 7, 1, 9, 9, 9, 9, 0, 1, 2, 1, 7, 9, 2, 8, 8, 8, 0, 1, 2, 2, 7, 9, 8, 3, 8, 8, 0, 1, 3, 3, 7, 9, 8, 8, 4, 8, 0, 1, 4, 4, 7, 9, 8, 8, 8, 5, 0, 1, 5, 5, 6, 7, 9, 9, 9, 9, 6, 0, 2, 1, 7, 7, 9, 9, 9, 9, 0, 7, 2, 1, 7, 9, 8, 8, 8, 8, 0, 1, 8, 2, 7, 9, 9, 9, 9, 9, 0, 1, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (0, 5), (6, 8), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0477_valid : lpqSparseCertificateCheck lpqOrder10Cert0477 = true := by
  decide +kernel

theorem lpqOrder10Cert0477_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0477 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0477_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0477.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0477 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0477 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0477 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0477 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0477 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0477 lpqOrder10Cert0477_semantic_valid) s

theorem lpqOrder10Cert0477_real_primal_bound (x : Fin lpqOrder10Cert0477.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0477 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0477 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0477 lpqOrder10Cert0477_valid x h

def lpqOrder10Cert0478 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1388,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 3, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 3, 3, 1, 1, 1, 1, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 9, 9, 9, 9, 0, 0, 2, 0, 7, 1, 9, 9, 9, 9, 0, 1, 2, 1, 9, 9, 2, 8, 8, 8, 0, 0, 2, 2, 9, 9, 8, 3, 8, 8, 0, 0, 3, 3, 9, 9, 8, 8, 4, 8, 0, 0, 4, 4, 9, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 7, 9, 9, 9, 9, 6, 0, 2, 0, 7, 7, 9, 9, 9, 9, 0, 7, 2, 0, 9, 9, 8, 8, 8, 8, 0, 0, 8, 2, 9, 9, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0478_valid : lpqSparseCertificateCheck lpqOrder10Cert0478 = true := by
  decide +kernel

theorem lpqOrder10Cert0478_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0478 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0478_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0478.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0478 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0478 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0478 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0478 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0478 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0478 lpqOrder10Cert0478_semantic_valid) s

theorem lpqOrder10Cert0478_real_primal_bound (x : Fin lpqOrder10Cert0478.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0478 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0478 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0478 lpqOrder10Cert0478_valid x h

def lpqOrder10Cert0479 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 1392,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 3, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 0, 0, 0, 0, 7, 1, 8, 8, 8, 9, 0, 1, 1, 0, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 7, 9, 9, 9, 5, 0, 0, 0, 5, 6, 7, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 7, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0479_valid : lpqSparseCertificateCheck lpqOrder10Cert0479 = true := by
  decide +kernel

theorem lpqOrder10Cert0479_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0479 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0479_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0479.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0479 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0479 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0479 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0479 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0479 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0479 lpqOrder10Cert0479_semantic_valid) s

theorem lpqOrder10Cert0479_real_primal_bound (x : Fin lpqOrder10Cert0479.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0479 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0479 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0479 lpqOrder10Cert0479_valid x h

end Erdos23
