module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2544 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6727,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 1, 3, 1, 4, 0, 2, 4, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 3, 5, 1, 3, 1, 4, 2, 2, 4, 0, 5, 3, 3, 1, 3, 1, 5, 3, 3, 5, 0, 6, 2, 4, 2, 5, 1, 3, 5, 3, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 0, 1, 0, 2, 0, 7, 1, 8, 7, 8, 0, 1, 2, 1, 2, 7, 8, 2, 7, 8, 0, 1, 2, 2, 2, 7, 8, 7, 3, 8, 0, 1, 3, 2, 3, 7, 8, 8, 7, 4, 0, 1, 2, 4, 2, 5, 8, 7, 7, 8, 5, 1, 0, 2, 0, 7, 6, 8, 7, 8, 0, 6, 2, 1, 2, 7, 8, 7, 7, 8, 0, 1, 7, 2, 0, 7, 8, 8, 7, 8, 0, 1, 2, 8, 2, 9, 8, 9, 9, 8, 0, 1, 0, 2, 9],
  demands := [(0, 1), (0, 4), (1, 3), (3, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(169, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2544_valid : lpqSparseCertificateCheck lpqOrder10Cert2544 = true := by
  decide +kernel

theorem lpqOrder10Cert2544_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2544 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2544_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2544.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2544 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2544 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2544 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2544 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2544 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2544 lpqOrder10Cert2544_semantic_valid) s

theorem lpqOrder10Cert2544_real_primal_bound (x : Fin lpqOrder10Cert2544.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2544 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2544 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2544 lpqOrder10Cert2544_valid x h

def lpqOrder10Cert2545 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6728,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 1, 1, 5, 3, 5, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 6, 4, 2, 2, 0, 7, 5, 3, 3, 1, 1, 3, 5, 5, 7, 0, 2, 6, 4, 6, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 6, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 1, 2, 6, 1, 8, 8, 9, 0, 1, 2, 1, 2, 6, 8, 2, 7, 9, 0, 1, 2, 2, 2, 6, 8, 7, 3, 9, 0, 1, 3, 3, 3, 6, 8, 9, 9, 4, 0, 1, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 1, 2, 6, 6, 8, 8, 9, 0, 6, 2, 1, 2, 6, 8, 7, 7, 9, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 2, 6, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2545_valid : lpqSparseCertificateCheck lpqOrder10Cert2545 = true := by
  decide +kernel

theorem lpqOrder10Cert2545_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2545 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2545_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2545.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2545 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2545 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2545 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2545 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2545 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2545 lpqOrder10Cert2545_semantic_valid) s

theorem lpqOrder10Cert2545_real_primal_bound (x : Fin lpqOrder10Cert2545.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2545 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2545 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2545 lpqOrder10Cert2545_valid x h

def lpqOrder10Cert2546 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6729,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 2, 6, 1, 8, 8, 9, 0, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 3, 8, 8, 9, 9, 4, 0, 0, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 2, 6, 6, 8, 8, 9, 0, 6, 2, 0, 2, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2546_valid : lpqSparseCertificateCheck lpqOrder10Cert2546 = true := by
  decide +kernel

theorem lpqOrder10Cert2546_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2546 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2546_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2546.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2546 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2546 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2546 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2546 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2546 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2546 lpqOrder10Cert2546_semantic_valid) s

theorem lpqOrder10Cert2546_real_primal_bound (x : Fin lpqOrder10Cert2546.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2546 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2546 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2546 lpqOrder10Cert2546_valid x h

def lpqOrder10Cert2547 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6730,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 1, 1, 5, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 4, 2, 0, 2, 5, 5, 3, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 4, 3, 3, 5, 5, 0, 2, 2, 6, 4, 1, 1, 3, 5, 5, 2, 0, 2, 6, 4, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 1, 5, 3, 1, 1, 6, 6, 4, 0, 2, 5, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 5, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 1, 5, 6, 1, 8, 8, 9, 0, 1, 2, 1, 6, 6, 8, 2, 7, 9, 0, 1, 2, 2, 6, 6, 8, 7, 3, 9, 0, 1, 3, 3, 6, 5, 6, 8, 8, 4, 9, 9, 2, 1, 4, 5, 6, 8, 8, 9, 5, 0, 2, 1, 5, 6, 6, 8, 8, 9, 0, 6, 2, 1, 6, 6, 8, 7, 7, 9, 0, 1, 7, 2, 6, 6, 8, 8, 8, 9, 0, 1, 2, 8, 6, 5, 6, 8, 8, 9, 9, 9, 2, 1, 9],
  demands := [(0, 2), (0, 3), (2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(198, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2547_valid : lpqSparseCertificateCheck lpqOrder10Cert2547 = true := by
  decide +kernel

theorem lpqOrder10Cert2547_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2547 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2547_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2547.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2547 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2547 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2547 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2547 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2547 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2547 lpqOrder10Cert2547_semantic_valid) s

theorem lpqOrder10Cert2547_real_primal_bound (x : Fin lpqOrder10Cert2547.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2547 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2547 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2547 lpqOrder10Cert2547_valid x h

def lpqOrder10Cert2548 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6731,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 5, 3, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 2, 0, 2, 6, 1, 8, 7, 8, 0, 1, 2, 1, 2, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 6, 8, 7, 8, 5, 0, 2, 0, 2, 6, 6, 8, 7, 8, 0, 6, 2, 0, 2, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 7, 8, 0, 0, 2, 8, 2, 8, 8, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 3), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(326, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2548_valid : lpqSparseCertificateCheck lpqOrder10Cert2548 = true := by
  decide +kernel

theorem lpqOrder10Cert2548_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2548 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2548_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2548.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2548 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2548 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2548 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2548 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2548 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2548 lpqOrder10Cert2548_semantic_valid) s

theorem lpqOrder10Cert2548_real_primal_bound (x : Fin lpqOrder10Cert2548.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2548 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2548 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2548 lpqOrder10Cert2548_valid x h

def lpqOrder10Cert2549 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6733,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 4, 4, 4, 3, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 3, 5, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 0, 6, 1, 9, 9, 9, 0, 1, 2, 2, 0, 9, 6, 2, 7, 8, 0, 0, 2, 2, 2, 9, 6, 7, 3, 8, 0, 0, 3, 3, 3, 9, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 6, 7, 7, 8, 0, 0, 7, 2, 2, 9, 6, 8, 8, 8, 0, 0, 2, 8, 2, 9, 6, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2549_valid : lpqSparseCertificateCheck lpqOrder10Cert2549 = true := by
  decide +kernel

theorem lpqOrder10Cert2549_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2549 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2549_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2549.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2549 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2549 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2549 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2549 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2549 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2549 lpqOrder10Cert2549_semantic_valid) s

theorem lpqOrder10Cert2549_real_primal_bound (x : Fin lpqOrder10Cert2549.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2549 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2549 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2549 lpqOrder10Cert2549_valid x h

def lpqOrder10Cert2550 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6734,
  edges := [(0, 5), (0, 6), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 5, 3, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 6, 6, 4, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 1, 6, 1, 9, 9, 9, 0, 1, 2, 2, 1, 6, 9, 2, 7, 8, 0, 1, 2, 2, 2, 6, 9, 7, 3, 8, 0, 1, 3, 3, 3, 6, 9, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 1, 6, 6, 9, 9, 9, 0, 6, 2, 2, 1, 6, 9, 7, 7, 8, 0, 1, 7, 2, 2, 6, 9, 8, 8, 8, 0, 1, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2550_valid : lpqSparseCertificateCheck lpqOrder10Cert2550 = true := by
  decide +kernel

theorem lpqOrder10Cert2550_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2550 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2550_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2550.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2550 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2550 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2550 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2550 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2550 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2550 lpqOrder10Cert2550_semantic_valid) s

theorem lpqOrder10Cert2550_real_primal_bound (x : Fin lpqOrder10Cert2550.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2550 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2550 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2550 lpqOrder10Cert2550_valid x h

def lpqOrder10Cert2551 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6735,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 2, 0, 6, 1, 9, 9, 9, 0, 1, 2, 2, 1, 9, 9, 2, 7, 8, 0, 0, 2, 2, 2, 9, 9, 7, 3, 8, 0, 0, 3, 3, 3, 9, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 2, 0, 6, 6, 9, 9, 9, 0, 6, 2, 2, 0, 9, 9, 7, 7, 8, 0, 0, 7, 2, 2, 9, 9, 8, 8, 8, 0, 0, 2, 8, 2, 9, 9, 9, 9, 9, 0, 0, 2, 2, 9],
  demands := [(5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2551_valid : lpqSparseCertificateCheck lpqOrder10Cert2551 = true := by
  decide +kernel

theorem lpqOrder10Cert2551_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2551 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2551_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2551.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2551 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2551 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2551 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2551 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2551 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2551 lpqOrder10Cert2551_semantic_valid) s

theorem lpqOrder10Cert2551_real_primal_bound (x : Fin lpqOrder10Cert2551.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2551 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2551 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2551 lpqOrder10Cert2551_valid x h

def lpqOrder10Cert2552 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6740,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 4, 4, 6, 2, 1, 5, 3, 1, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 4, 6, 2, 2, 0, 6, 5, 1, 3, 5, 2, 2, 4, 4, 6, 0, 3, 5, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 5, 4, 0, 2, 4, 1, 3, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 5, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 7, 9, 0, 2, 0, 0, 6, 1, 8, 8, 7, 9, 1, 2, 0, 1, 8, 6, 2, 7, 7, 9, 0, 2, 2, 0, 8, 6, 7, 3, 7, 9, 0, 3, 3, 0, 8, 6, 7, 7, 4, 9, 0, 4, 2, 0, 9, 9, 8, 8, 7, 5, 0, 2, 0, 5, 6, 6, 8, 8, 7, 9, 6, 2, 0, 0, 8, 6, 7, 7, 7, 9, 0, 7, 2, 0, 8, 6, 8, 8, 7, 9, 0, 2, 8, 0, 9, 9, 8, 8, 7, 9, 0, 2, 0, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 5), (4, 5), (6, 7), (7, 9)],
  weights := [25, 25, 25, 49, 25, 25, 49, 25, 25],
  dualCuts := [(206, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2552_valid : lpqSparseCertificateCheck lpqOrder10Cert2552 = true := by
  decide +kernel

theorem lpqOrder10Cert2552_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2552 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2552_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2552.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2552 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2552 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2552 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2552 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2552 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2552 lpqOrder10Cert2552_semantic_valid) s

theorem lpqOrder10Cert2552_real_primal_bound (x : Fin lpqOrder10Cert2552.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2552 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2552 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2552 lpqOrder10Cert2552_valid x h

def lpqOrder10Cert2553 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6747,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 1, 6, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 8, 0, 0, 2, 2, 2, 8, 9, 7, 3, 8, 0, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 1, 6, 6, 8, 8, 8, 0, 6, 2, 0, 1, 8, 9, 7, 7, 8, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2553_valid : lpqSparseCertificateCheck lpqOrder10Cert2553 = true := by
  decide +kernel

theorem lpqOrder10Cert2553_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2553 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2553_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2553.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2553 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2553 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2553 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2553 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2553 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2553 lpqOrder10Cert2553_semantic_valid) s

theorem lpqOrder10Cert2553_real_primal_bound (x : Fin lpqOrder10Cert2553.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2553 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2553 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2553 lpqOrder10Cert2553_valid x h

def lpqOrder10Cert2554 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6748,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 9, 9, 9, 0, 1, 2, 0, 1, 8, 9, 2, 7, 8, 0, 0, 2, 2, 2, 8, 9, 7, 3, 8, 0, 0, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 9, 7, 7, 8, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2554_valid : lpqSparseCertificateCheck lpqOrder10Cert2554 = true := by
  decide +kernel

theorem lpqOrder10Cert2554_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2554 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2554_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2554.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2554 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2554 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2554 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2554 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2554 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2554 lpqOrder10Cert2554_semantic_valid) s

theorem lpqOrder10Cert2554_real_primal_bound (x : Fin lpqOrder10Cert2554.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2554 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2554 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2554 lpqOrder10Cert2554_valid x h

def lpqOrder10Cert2555 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6757,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 1, 6, 1, 8, 8, 9, 0, 1, 2, 1, 1, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 3, 6, 9, 9, 9, 4, 0, 1, 2, 1, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 1, 6, 6, 8, 8, 9, 0, 6, 2, 0, 1, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 1, 6, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 4), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2555_valid : lpqSparseCertificateCheck lpqOrder10Cert2555 = true := by
  decide +kernel

theorem lpqOrder10Cert2555_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2555 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2555_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2555.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2555 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2555 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2555 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2555 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2555 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2555 lpqOrder10Cert2555_semantic_valid) s

theorem lpqOrder10Cert2555_real_primal_bound (x : Fin lpqOrder10Cert2555.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2555 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2555 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2555 lpqOrder10Cert2555_valid x h

def lpqOrder10Cert2556 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6758,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 3, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 6, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 1, 1, 6, 1, 8, 8, 8, 0, 1, 2, 1, 1, 6, 8, 2, 7, 8, 0, 1, 2, 2, 2, 6, 8, 7, 3, 8, 0, 1, 3, 3, 3, 6, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 1, 1, 6, 6, 8, 8, 8, 0, 6, 2, 1, 1, 6, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 8, 8, 0, 1, 2, 8, 1, 6, 9, 9, 9, 9, 0, 1, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2556_valid : lpqSparseCertificateCheck lpqOrder10Cert2556 = true := by
  decide +kernel

theorem lpqOrder10Cert2556_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2556 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2556_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2556.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2556 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2556 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2556 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2556 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2556 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2556 lpqOrder10Cert2556_semantic_valid) s

theorem lpqOrder10Cert2556_real_primal_bound (x : Fin lpqOrder10Cert2556.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2556 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2556 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2556 lpqOrder10Cert2556_valid x h

def lpqOrder10Cert2557 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6759,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 2, 1, 0, 6, 1, 8, 8, 8, 0, 1, 2, 1, 1, 9, 8, 2, 7, 8, 0, 1, 2, 2, 2, 9, 8, 7, 3, 8, 0, 1, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 9, 9, 9, 5, 0, 2, 1, 0, 6, 6, 9, 9, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 8, 8, 0, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 2, 1, 9],
  demands := [(5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2557_valid : lpqSparseCertificateCheck lpqOrder10Cert2557 = true := by
  decide +kernel

theorem lpqOrder10Cert2557_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2557 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2557_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2557.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2557 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2557 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2557 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2557 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2557 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2557 lpqOrder10Cert2557_semantic_valid) s

theorem lpqOrder10Cert2557_real_primal_bound (x : Fin lpqOrder10Cert2557.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2557 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2557 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2557 lpqOrder10Cert2557_valid x h

def lpqOrder10Cert2558 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6766,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 8, 8, 8, 0, 1, 2, 1, 1, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2558_valid : lpqSparseCertificateCheck lpqOrder10Cert2558 = true := by
  decide +kernel

theorem lpqOrder10Cert2558_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2558 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2558_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2558.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2558 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2558 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2558 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2558 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2558 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2558 lpqOrder10Cert2558_semantic_valid) s

theorem lpqOrder10Cert2558_real_primal_bound (x : Fin lpqOrder10Cert2558.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2558 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2558 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2558 lpqOrder10Cert2558_valid x h

def lpqOrder10Cert2559 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6818,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 3, 1, 2, 4, 2, 0, 6, 6, 3, 1, 5, 3, 4, 2, 4, 6, 0, 2, 3, 5, 1, 3, 4, 2, 4, 6, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 5, 5, 2, 0, 4, 2, 3, 1, 3, 5, 1, 1, 2, 4, 0, 2, 1, 1, 1, 3, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 0, 6, 1, 9, 7, 8, 8, 1, 0, 1, 1, 7, 9, 2, 7, 8, 8, 0, 2, 1, 2, 7, 6, 7, 3, 8, 8, 0, 3, 1, 0, 6, 8, 9, 7, 4, 8, 1, 0, 4, 1, 6, 8, 9, 7, 8, 5, 1, 0, 5, 1, 6, 6, 7, 7, 8, 8, 6, 0, 1, 0, 7, 6, 7, 7, 8, 8, 0, 7, 1, 0, 6, 8, 9, 7, 8, 8, 1, 0, 8, 1, 9, 9, 9, 7, 8, 8, 0, 0, 1, 9],
  demands := [(0, 4), (0, 5), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(4, ((24 : ℚ) / (1 : ℚ))), (152, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2559_valid : lpqSparseCertificateCheck lpqOrder10Cert2559 = true := by
  decide +kernel

theorem lpqOrder10Cert2559_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2559 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2559_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2559.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2559 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2559 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2559 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2559 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2559 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2559 lpqOrder10Cert2559_semantic_valid) s

theorem lpqOrder10Cert2559_real_primal_bound (x : Fin lpqOrder10Cert2559.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2559 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2559 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2559 lpqOrder10Cert2559_valid x h

def lpqOrder10Cert2560 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6828,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 9), (5, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 4, 5, 3, 1, 3, 1, 4, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 3, 5, 1, 3, 2, 3, 5, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 5, 4, 2, 0, 4, 2, 3, 3, 3, 1, 1, 2, 2, 4, 0, 2, 1, 1, 1, 1, 3, 4, 2, 2, 2, 0, 3, 2, 4, 2, 2, 1, 1, 3, 1, 3, 0],
  parents := [0, 6, 8, 7, 9, 0, 0, 9, 0, 5, 6, 1, 8, 7, 9, 0, 1, 2, 1, 5, 8, 8, 2, 7, 9, 9, 0, 2, 2, 7, 8, 8, 7, 3, 9, 9, 0, 3, 2, 7, 5, 6, 7, 7, 4, 9, 0, 9, 0, 4, 5, 6, 8, 7, 9, 5, 0, 9, 0, 5, 6, 6, 8, 7, 9, 0, 6, 9, 0, 5, 8, 8, 7, 7, 9, 9, 0, 7, 2, 7, 8, 8, 8, 7, 9, 0, 0, 2, 8, 5, 5, 6, 7, 7, 9, 9, 0, 9, 0, 9],
  demands := [(0, 3), (1, 3), (1, 9), (4, 6), (4, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2560_valid : lpqSparseCertificateCheck lpqOrder10Cert2560 = true := by
  decide +kernel

theorem lpqOrder10Cert2560_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2560 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2560_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2560.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2560 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2560 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2560 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2560 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2560 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2560 lpqOrder10Cert2560_semantic_valid) s

theorem lpqOrder10Cert2560_real_primal_bound (x : Fin lpqOrder10Cert2560.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2560 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2560 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2560 lpqOrder10Cert2560_valid x h

def lpqOrder10Cert2561 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6829,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 6, 7, 9, 9, 0, 0, 1, 1, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 0, 6, 7, 2, 8, 8, 0, 1, 2, 2, 3, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 9, 9, 5, 0, 1, 1, 0, 6, 6, 7, 9, 9, 0, 6, 1, 1, 0, 6, 7, 7, 8, 8, 0, 1, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 3, 9, 6, 8, 9, 9, 0, 0, 1, 3, 9],
  demands := [(0, 2), (5, 7), (5, 8), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2561_valid : lpqSparseCertificateCheck lpqOrder10Cert2561 = true := by
  decide +kernel

theorem lpqOrder10Cert2561_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2561 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2561_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2561.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2561 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2561 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2561 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2561 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2561 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2561 lpqOrder10Cert2561_semantic_valid) s

theorem lpqOrder10Cert2561_real_primal_bound (x : Fin lpqOrder10Cert2561.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2561 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2561 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2561 lpqOrder10Cert2561_valid x h

def lpqOrder10Cert2562 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6833,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 2, 3, 1, 3, 1, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 0, 2, 8, 8, 7, 3, 8, 9, 0, 0, 3, 0, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(274, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2562_valid : lpqSparseCertificateCheck lpqOrder10Cert2562 = true := by
  decide +kernel

theorem lpqOrder10Cert2562_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2562 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2562_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2562.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2562 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2562 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2562 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2562 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2562 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2562 lpqOrder10Cert2562_semantic_valid) s

theorem lpqOrder10Cert2562_real_primal_bound (x : Fin lpqOrder10Cert2562.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2562 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2562 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2562 lpqOrder10Cert2562_valid x h

def lpqOrder10Cert2563 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6837,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 0, 0, 8, 7, 2, 8, 8, 0, 1, 2, 2, 0, 8, 6, 8, 3, 8, 0, 0, 2, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 8, 8, 0, 1, 7, 2, 0, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 8, 9, 9, 0, 0, 1, 0, 9],
  demands := [(1, 3), (1, 4), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2563_valid : lpqSparseCertificateCheck lpqOrder10Cert2563 = true := by
  decide +kernel

theorem lpqOrder10Cert2563_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2563 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2563_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2563.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2563 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2563 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2563 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2563 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2563 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2563 lpqOrder10Cert2563_semantic_valid) s

theorem lpqOrder10Cert2563_real_primal_bound (x : Fin lpqOrder10Cert2563.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2563 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2563 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2563 lpqOrder10Cert2563_valid x h

def lpqOrder10Cert2564 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6838,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 4, 4, 5, 3, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 5, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 0, 6, 7, 2, 8, 8, 0, 1, 2, 1, 0, 8, 8, 7, 3, 8, 0, 0, 1, 3, 3, 8, 8, 7, 8, 4, 0, 0, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 0, 0, 6, 6, 7, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 8, 8, 0, 1, 7, 1, 0, 8, 8, 7, 8, 8, 0, 0, 1, 8, 0, 9, 6, 7, 9, 9, 0, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2564_valid : lpqSparseCertificateCheck lpqOrder10Cert2564 = true := by
  decide +kernel

theorem lpqOrder10Cert2564_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2564 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2564_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2564.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2564 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2564 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2564 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2564 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2564 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2564 lpqOrder10Cert2564_semantic_valid) s

theorem lpqOrder10Cert2564_real_primal_bound (x : Fin lpqOrder10Cert2564.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2564 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2564 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2564 lpqOrder10Cert2564_valid x h

def lpqOrder10Cert2565 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6839,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 4, 2, 0, 3, 3, 5, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 5, 4, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 8, 9, 0, 1, 1, 1, 0, 8, 7, 2, 8, 9, 0, 1, 2, 2, 0, 8, 8, 8, 3, 9, 0, 0, 1, 3, 3, 9, 6, 8, 9, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 8, 9, 0, 1, 7, 1, 0, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 6, 8, 9, 9, 0, 0, 1, 0, 9],
  demands := [(1, 4), (2, 4), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2565_valid : lpqSparseCertificateCheck lpqOrder10Cert2565 = true := by
  decide +kernel

theorem lpqOrder10Cert2565_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2565 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2565_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2565.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2565 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2565 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2565 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2565 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2565 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2565 lpqOrder10Cert2565_semantic_valid) s

theorem lpqOrder10Cert2565_real_primal_bound (x : Fin lpqOrder10Cert2565.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2565 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2565 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2565 lpqOrder10Cert2565_valid x h

def lpqOrder10Cert2566 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6840,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 0, 8, 7, 2, 8, 8, 0, 1, 2, 2, 0, 8, 8, 8, 3, 8, 0, 0, 1, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 8, 8, 0, 1, 7, 1, 0, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 6, 8, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7), (7, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2566_valid : lpqSparseCertificateCheck lpqOrder10Cert2566 = true := by
  decide +kernel

theorem lpqOrder10Cert2566_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2566 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2566_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2566.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2566 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2566 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2566 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2566 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2566 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2566 lpqOrder10Cert2566_semantic_valid) s

theorem lpqOrder10Cert2566_real_primal_bound (x : Fin lpqOrder10Cert2566.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2566 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2566 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2566 lpqOrder10Cert2566_valid x h

def lpqOrder10Cert2567 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6848,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 0, 0, 0, 1, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 8, 8, 0, 0, 2, 2, 0, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 9, 9, 5, 0, 0, 1, 0, 6, 6, 7, 9, 9, 0, 6, 0, 1, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 3, 9, 6, 7, 9, 9, 0, 0, 0, 3, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2567_valid : lpqSparseCertificateCheck lpqOrder10Cert2567 = true := by
  decide +kernel

theorem lpqOrder10Cert2567_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2567 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2567_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2567.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2567 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2567 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2567 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2567 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2567 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2567 lpqOrder10Cert2567_semantic_valid) s

theorem lpqOrder10Cert2567_real_primal_bound (x : Fin lpqOrder10Cert2567.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2567 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2567 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2567 lpqOrder10Cert2567_valid x h

def lpqOrder10Cert2568 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6851,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 8, 8, 0, 0, 2, 2, 0, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 0, 0, 6, 6, 7, 8, 8, 0, 6, 0, 0, 0, 7, 7, 7, 8, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 7, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2568_valid : lpqSparseCertificateCheck lpqOrder10Cert2568 = true := by
  decide +kernel

theorem lpqOrder10Cert2568_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2568 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2568_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2568.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2568 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2568 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2568 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2568 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2568 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2568 lpqOrder10Cert2568_semantic_valid) s

theorem lpqOrder10Cert2568_real_primal_bound (x : Fin lpqOrder10Cert2568.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2568 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2568 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2568 lpqOrder10Cert2568_valid x h

def lpqOrder10Cert2569 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6873,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 7, 8, 0, 1, 1, 0, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 2, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 8, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 6, 9, 9, 9, 8, 0, 1, 1, 2, 9],
  demands := [(1, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2569_valid : lpqSparseCertificateCheck lpqOrder10Cert2569 = true := by
  decide +kernel

theorem lpqOrder10Cert2569_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2569 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2569_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2569.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2569 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2569 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2569 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2569 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2569 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2569 lpqOrder10Cert2569_semantic_valid) s

theorem lpqOrder10Cert2569_real_primal_bound (x : Fin lpqOrder10Cert2569.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2569 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2569 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2569 lpqOrder10Cert2569_valid x h

def lpqOrder10Cert2570 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6874,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 1, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 6, 9, 9, 9, 8, 0, 1, 1, 1, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2570_valid : lpqSparseCertificateCheck lpqOrder10Cert2570 = true := by
  decide +kernel

theorem lpqOrder10Cert2570_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2570 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2570_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2570.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2570 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2570 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2570 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2570 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2570 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2570 lpqOrder10Cert2570_semantic_valid) s

theorem lpqOrder10Cert2570_real_primal_bound (x : Fin lpqOrder10Cert2570.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2570 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2570 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2570 lpqOrder10Cert2570_valid x h

def lpqOrder10Cert2571 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6883,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 0, 0, 8, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 6, 8, 3, 8, 0, 0, 2, 3, 3, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 8, 8, 0, 1, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [(1, 3), (1, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2571_valid : lpqSparseCertificateCheck lpqOrder10Cert2571 = true := by
  decide +kernel

theorem lpqOrder10Cert2571_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2571 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2571_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2571.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2571 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2571 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2571 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2571 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2571 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2571 lpqOrder10Cert2571_semantic_valid) s

theorem lpqOrder10Cert2571_real_primal_bound (x : Fin lpqOrder10Cert2571.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2571 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2571 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2571 lpqOrder10Cert2571_valid x h

def lpqOrder10Cert2572 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6884,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 5, 3, 1, 1, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 5, 5, 4, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 4, 2, 0, 2, 1, 3, 1, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 7, 8, 8, 0, 1, 1, 0, 0, 7, 7, 2, 8, 8, 0, 1, 2, 2, 2, 8, 7, 8, 3, 8, 0, 1, 0, 3, 3, 8, 7, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 7, 8, 8, 0, 6, 1, 0, 0, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 7, 8, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(1, 3), (1, 4), (5, 6), (6, 8), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2572_valid : lpqSparseCertificateCheck lpqOrder10Cert2572 = true := by
  decide +kernel

theorem lpqOrder10Cert2572_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2572 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2572_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2572.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2572 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2572 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2572 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2572 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2572 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2572 lpqOrder10Cert2572_semantic_valid) s

theorem lpqOrder10Cert2572_real_primal_bound (x : Fin lpqOrder10Cert2572.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2572 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2572 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2572 lpqOrder10Cert2572_valid x h

def lpqOrder10Cert2573 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6886,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 3, 1, 1, 3, 2, 3, 2, 0, 2, 2, 3, 3, 1, 1, 2, 1, 4, 2, 0, 2, 3, 3, 3, 1, 2, 1, 4, 2, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 2, 1, 3, 3, 3, 2, 0, 2, 2, 1, 2, 1, 1, 3, 3, 2, 2, 0, 2, 1, 2, 3, 1, 1, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 1, 3, 1, 1, 1, 2, 2, 2, 2, 1, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 8, 5, 8, 6, 1, 7, 7, 8, 0, 1, 1, 6, 1, 6, 7, 2, 7, 8, 8, 1, 2, 7, 2, 6, 7, 7, 3, 8, 8, 1, 3, 7, 3, 5, 6, 7, 7, 4, 8, 8, 8, 4, 8, 5, 6, 7, 7, 8, 5, 0, 8, 5, 8, 6, 6, 7, 7, 8, 0, 6, 1, 6, 1, 6, 7, 7, 7, 8, 8, 1, 7, 7, 1, 5, 6, 7, 7, 8, 8, 8, 8, 8, 8, 6, 9, 9, 9, 8, 8, 1, 1, 9, 9],
  demands := [(0, 2), (0, 3)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2573_valid : lpqSparseCertificateCheck lpqOrder10Cert2573 = true := by
  decide +kernel

theorem lpqOrder10Cert2573_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2573 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2573_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2573.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2573 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2573 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2573 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2573 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2573 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2573 lpqOrder10Cert2573_semantic_valid) s

theorem lpqOrder10Cert2573_real_primal_bound (x : Fin lpqOrder10Cert2573.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2573 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2573 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2573 lpqOrder10Cert2573_valid x h

def lpqOrder10Cert2574 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6888,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 7, 9, 0, 1, 1, 1, 1, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2574_valid : lpqSparseCertificateCheck lpqOrder10Cert2574 = true := by
  decide +kernel

theorem lpqOrder10Cert2574_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2574 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2574_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2574.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2574 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2574 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2574 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2574 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2574 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2574 lpqOrder10Cert2574_semantic_valid) s

theorem lpqOrder10Cert2574_real_primal_bound (x : Fin lpqOrder10Cert2574.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2574 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2574 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2574 lpqOrder10Cert2574_valid x h

def lpqOrder10Cert2575 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6895,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 0, 0, 0, 1, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 8, 8, 0, 0, 2, 2, 2, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 9, 9, 5, 0, 0, 1, 0, 6, 6, 7, 9, 9, 0, 6, 0, 1, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 2, 9, 6, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2575_valid : lpqSparseCertificateCheck lpqOrder10Cert2575 = true := by
  decide +kernel

theorem lpqOrder10Cert2575_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2575 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2575_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2575.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2575 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2575 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2575 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2575 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2575 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2575 lpqOrder10Cert2575_semantic_valid) s

theorem lpqOrder10Cert2575_real_primal_bound (x : Fin lpqOrder10Cert2575.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2575 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2575 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2575 lpqOrder10Cert2575_valid x h

def lpqOrder10Cert2576 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6896,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 7, 9, 0, 1, 1, 0, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 1, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 6, 9, 9, 7, 9, 0, 1, 1, 2, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2576_valid : lpqSparseCertificateCheck lpqOrder10Cert2576 = true := by
  decide +kernel

theorem lpqOrder10Cert2576_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2576 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2576_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2576.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2576 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2576 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2576 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2576 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2576 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2576 lpqOrder10Cert2576_semantic_valid) s

theorem lpqOrder10Cert2576_real_primal_bound (x : Fin lpqOrder10Cert2576.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2576 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2576 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2576 lpqOrder10Cert2576_valid x h

def lpqOrder10Cert2577 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6897,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 1, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 6, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2577_valid : lpqSparseCertificateCheck lpqOrder10Cert2577 = true := by
  decide +kernel

theorem lpqOrder10Cert2577_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2577 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2577_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2577.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2577 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2577 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2577 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2577 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2577 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2577 lpqOrder10Cert2577_semantic_valid) s

theorem lpqOrder10Cert2577_real_primal_bound (x : Fin lpqOrder10Cert2577.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2577 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2577 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2577 lpqOrder10Cert2577_valid x h

def lpqOrder10Cert2578 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6905,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 0, 0, 7, 7, 2, 8, 8, 9, 0, 2, 2, 2, 8, 6, 8, 3, 8, 9, 0, 0, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2578_valid : lpqSparseCertificateCheck lpqOrder10Cert2578 = true := by
  decide +kernel

theorem lpqOrder10Cert2578_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2578 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2578_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2578.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2578 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2578 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2578 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2578 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2578 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2578 lpqOrder10Cert2578_semantic_valid) s

theorem lpqOrder10Cert2578_real_primal_bound (x : Fin lpqOrder10Cert2578.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2578 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2578 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2578 lpqOrder10Cert2578_valid x h

def lpqOrder10Cert2579 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6906,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 1, 0, 0, 6, 1, 7, 7, 9, 0, 1, 1, 1, 1, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 3, 1, 9, 9, 9, 8, 4, 0, 0, 1, 0, 4, 5, 6, 8, 8, 9, 5, 0, 1, 0, 0, 6, 6, 8, 8, 9, 0, 6, 1, 0, 0, 6, 7, 7, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 9, 8, 9, 0, 0, 1, 0, 9],
  demands := [(3, 4), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2579_valid : lpqSparseCertificateCheck lpqOrder10Cert2579 = true := by
  decide +kernel

theorem lpqOrder10Cert2579_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2579 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2579_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2579.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2579 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2579 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2579 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2579 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2579 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2579 lpqOrder10Cert2579_semantic_valid) s

theorem lpqOrder10Cert2579_real_primal_bound (x : Fin lpqOrder10Cert2579.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2579 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2579 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2579 lpqOrder10Cert2579_valid x h

def lpqOrder10Cert2580 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6907,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 6, 7, 7, 3, 8, 0, 1, 3, 1, 1, 8, 8, 8, 7, 4, 0, 0, 1, 4, 4, 5, 6, 8, 7, 8, 5, 0, 1, 0, 0, 6, 6, 8, 7, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 0, 1, 8, 0, 9, 9, 9, 7, 9, 0, 0, 1, 0, 9],
  demands := [(0, 3), (3, 4), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2580_valid : lpqSparseCertificateCheck lpqOrder10Cert2580 = true := by
  decide +kernel

theorem lpqOrder10Cert2580_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2580 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2580_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2580.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2580 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2580 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2580 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2580 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2580 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2580 lpqOrder10Cert2580_semantic_valid) s

theorem lpqOrder10Cert2580_real_primal_bound (x : Fin lpqOrder10Cert2580.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2580 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2580 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2580 lpqOrder10Cert2580_valid x h

def lpqOrder10Cert2581 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6908,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 1, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 6, 8, 9, 8, 5, 0, 1, 0, 0, 6, 6, 8, 9, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 9, 8, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2581_valid : lpqSparseCertificateCheck lpqOrder10Cert2581 = true := by
  decide +kernel

theorem lpqOrder10Cert2581_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2581 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2581_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2581.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2581 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2581 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2581 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2581 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2581 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2581 lpqOrder10Cert2581_semantic_valid) s

theorem lpqOrder10Cert2581_real_primal_bound (x : Fin lpqOrder10Cert2581.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2581 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2581 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2581 lpqOrder10Cert2581_valid x h

def lpqOrder10Cert2582 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6909,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 6, 8, 9, 8, 5, 0, 1, 0, 0, 6, 6, 8, 9, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 9, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2582_valid : lpqSparseCertificateCheck lpqOrder10Cert2582 = true := by
  decide +kernel

theorem lpqOrder10Cert2582_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2582 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2582_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2582.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2582 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2582 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2582 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2582 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2582 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2582 lpqOrder10Cert2582_semantic_valid) s

theorem lpqOrder10Cert2582_real_primal_bound (x : Fin lpqOrder10Cert2582.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2582 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2582 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2582 lpqOrder10Cert2582_valid x h

def lpqOrder10Cert2583 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6918,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 1, 6, 1, 7, 7, 9, 0, 1, 1, 0, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 1, 6, 6, 8, 8, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 6, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 7), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2583_valid : lpqSparseCertificateCheck lpqOrder10Cert2583 = true := by
  decide +kernel

theorem lpqOrder10Cert2583_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2583 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2583_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2583.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2583 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2583 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2583 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2583 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2583 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2583 lpqOrder10Cert2583_semantic_valid) s

theorem lpqOrder10Cert2583_real_primal_bound (x : Fin lpqOrder10Cert2583.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2583 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2583 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2583 lpqOrder10Cert2583_valid x h

def lpqOrder10Cert2584 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6919,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 9, 0, 1, 1, 0, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 9, 0, 1, 7, 2, 1, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2584_valid : lpqSparseCertificateCheck lpqOrder10Cert2584 = true := by
  decide +kernel

theorem lpqOrder10Cert2584_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2584 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2584_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2584.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2584 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2584 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2584 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2584 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2584 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2584 lpqOrder10Cert2584_semantic_valid) s

theorem lpqOrder10Cert2584_real_primal_bound (x : Fin lpqOrder10Cert2584.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2584 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2584 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2584 lpqOrder10Cert2584_valid x h

def lpqOrder10Cert2585 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6929,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 0, 1, 1, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 9, 7, 2, 7, 8, 0, 1, 2, 2, 2, 9, 7, 7, 3, 8, 0, 1, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 9, 9, 9, 5, 0, 1, 1, 0, 6, 6, 9, 9, 9, 0, 6, 1, 1, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [(5, 7), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2585_valid : lpqSparseCertificateCheck lpqOrder10Cert2585 = true := by
  decide +kernel

theorem lpqOrder10Cert2585_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2585 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2585_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2585.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2585 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2585 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2585 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2585 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2585 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2585 lpqOrder10Cert2585_semantic_valid) s

theorem lpqOrder10Cert2585_real_primal_bound (x : Fin lpqOrder10Cert2585.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2585 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2585 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2585 lpqOrder10Cert2585_valid x h

def lpqOrder10Cert2586 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 6936,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 6, 8, 8, 8, 5, 0, 1, 0, 0, 6, 6, 8, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(5, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2586_valid : lpqSparseCertificateCheck lpqOrder10Cert2586 = true := by
  decide +kernel

theorem lpqOrder10Cert2586_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2586 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2586_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2586.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2586 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2586 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2586 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2586 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2586 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2586 lpqOrder10Cert2586_semantic_valid) s

theorem lpqOrder10Cert2586_real_primal_bound (x : Fin lpqOrder10Cert2586.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2586 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2586 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2586 lpqOrder10Cert2586_valid x h

def lpqOrder10Cert2587 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7031,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 0, 7, 7, 2, 8, 8, 0, 0, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 0, 0, 6, 6, 7, 8, 8, 0, 6, 0, 0, 0, 7, 7, 7, 8, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2587_valid : lpqSparseCertificateCheck lpqOrder10Cert2587 = true := by
  decide +kernel

theorem lpqOrder10Cert2587_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2587 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2587_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2587.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2587 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2587 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2587 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2587 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2587 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2587 lpqOrder10Cert2587_semantic_valid) s

theorem lpqOrder10Cert2587_real_primal_bound (x : Fin lpqOrder10Cert2587.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2587 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2587 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2587 lpqOrder10Cert2587_valid x h

def lpqOrder10Cert2588 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7032,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 0, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 0, 5, 6, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 8, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2588_valid : lpqSparseCertificateCheck lpqOrder10Cert2588 = true := by
  decide +kernel

theorem lpqOrder10Cert2588_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2588 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2588_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2588.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2588 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2588 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2588 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2588 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2588 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2588 lpqOrder10Cert2588_semantic_valid) s

theorem lpqOrder10Cert2588_real_primal_bound (x : Fin lpqOrder10Cert2588.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2588 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2588 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2588 lpqOrder10Cert2588_valid x h

def lpqOrder10Cert2589 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7035,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 0, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 0, 2, 2, 2, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 8, 8, 5, 0, 0, 0, 0, 6, 6, 7, 8, 8, 0, 6, 0, 0, 0, 7, 7, 7, 8, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2589_valid : lpqSparseCertificateCheck lpqOrder10Cert2589 = true := by
  decide +kernel

theorem lpqOrder10Cert2589_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2589 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2589_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2589.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2589 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2589 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2589 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2589 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2589 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2589 lpqOrder10Cert2589_semantic_valid) s

theorem lpqOrder10Cert2589_real_primal_bound (x : Fin lpqOrder10Cert2589.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2589 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2589 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2589 lpqOrder10Cert2589_valid x h

def lpqOrder10Cert2590 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7036,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 0, 0, 0, 0, 0, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2590_valid : lpqSparseCertificateCheck lpqOrder10Cert2590 = true := by
  decide +kernel

theorem lpqOrder10Cert2590_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2590 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2590_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2590.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2590 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2590 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2590 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2590 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2590 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2590 lpqOrder10Cert2590_semantic_valid) s

theorem lpqOrder10Cert2590_real_primal_bound (x : Fin lpqOrder10Cert2590.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2590 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2590 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2590 lpqOrder10Cert2590_valid x h

def lpqOrder10Cert2591 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7058,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 5, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 9, 0, 0, 1, 0, 2, 6, 1, 7, 7, 9, 0, 1, 1, 1, 2, 8, 7, 2, 7, 9, 0, 1, 2, 2, 2, 6, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 7, 9, 9, 4, 0, 1, 2, 2, 4, 5, 6, 8, 7, 9, 5, 0, 1, 0, 2, 6, 6, 8, 7, 9, 0, 6, 1, 0, 2, 6, 7, 7, 7, 9, 0, 1, 7, 1, 2, 8, 8, 8, 7, 9, 0, 0, 1, 8, 2, 8, 7, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 4), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(334, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2591_valid : lpqSparseCertificateCheck lpqOrder10Cert2591 = true := by
  decide +kernel

theorem lpqOrder10Cert2591_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2591 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2591_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2591.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2591 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2591 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2591 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2591 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2591 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2591 lpqOrder10Cert2591_semantic_valid) s

theorem lpqOrder10Cert2591_real_primal_bound (x : Fin lpqOrder10Cert2591.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2591 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2591 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2591 lpqOrder10Cert2591_valid x h

end Erdos23
