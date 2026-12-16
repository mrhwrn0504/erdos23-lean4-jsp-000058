module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1584 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4097,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 9, 0, 2, 2, 2, 7, 9, 7, 3, 7, 9, 0, 3, 3, 3, 7, 9, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1584_valid : lpqSparseCertificateCheck lpqOrder10Cert1584 = true := by
  decide +kernel

theorem lpqOrder10Cert1584_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1584 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1584_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1584.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1584 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1584 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1584 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1584 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1584 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1584 lpqOrder10Cert1584_semantic_valid) s

theorem lpqOrder10Cert1584_real_primal_bound (x : Fin lpqOrder10Cert1584.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1584 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1584 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1584 lpqOrder10Cert1584_valid x h

def lpqOrder10Cert1585 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4101,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 0, 7, 8, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 7, 7, 5, 0, 0, 1, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 9, 7, 7, 9, 0, 0, 1, 9],
  demands := [(3, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1585_valid : lpqSparseCertificateCheck lpqOrder10Cert1585 = true := by
  decide +kernel

theorem lpqOrder10Cert1585_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1585 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1585_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1585.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1585 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1585 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1585 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1585 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1585 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1585 lpqOrder10Cert1585_semantic_valid) s

theorem lpqOrder10Cert1585_real_primal_bound (x : Fin lpqOrder10Cert1585.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1585 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1585 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1585 lpqOrder10Cert1585_valid x h

def lpqOrder10Cert1586 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4102,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 0, 9, 6, 9, 9, 7, 5, 0, 0, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 9, 6, 9, 9, 7, 9, 0, 0, 2, 9],
  demands := [(1, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1586_valid : lpqSparseCertificateCheck lpqOrder10Cert1586 = true := by
  decide +kernel

theorem lpqOrder10Cert1586_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1586 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1586_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1586.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1586 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1586 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1586 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1586 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1586 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1586 lpqOrder10Cert1586_semantic_valid) s

theorem lpqOrder10Cert1586_real_primal_bound (x : Fin lpqOrder10Cert1586.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1586 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1586 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1586 lpqOrder10Cert1586_valid x h

def lpqOrder10Cert1587 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4103,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 1, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 9, 9, 7, 9, 0, 0, 1, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1587_valid : lpqSparseCertificateCheck lpqOrder10Cert1587 = true := by
  decide +kernel

theorem lpqOrder10Cert1587_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1587 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1587_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1587.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1587 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1587 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1587 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1587 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1587 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1587 lpqOrder10Cert1587_semantic_valid) s

theorem lpqOrder10Cert1587_real_primal_bound (x : Fin lpqOrder10Cert1587.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1587 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1587 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1587 lpqOrder10Cert1587_valid x h

def lpqOrder10Cert1588 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4104,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1588_valid : lpqSparseCertificateCheck lpqOrder10Cert1588 = true := by
  decide +kernel

theorem lpqOrder10Cert1588_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1588 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1588_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1588.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1588 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1588 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1588 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1588 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1588 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1588 lpqOrder10Cert1588_semantic_valid) s

theorem lpqOrder10Cert1588_real_primal_bound (x : Fin lpqOrder10Cert1588.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1588 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1588 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1588 lpqOrder10Cert1588_valid x h

def lpqOrder10Cert1589 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4105,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1589_valid : lpqSparseCertificateCheck lpqOrder10Cert1589 = true := by
  decide +kernel

theorem lpqOrder10Cert1589_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1589 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1589_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1589.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1589 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1589 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1589 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1589 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1589 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1589 lpqOrder10Cert1589_semantic_valid) s

theorem lpqOrder10Cert1589_real_primal_bound (x : Fin lpqOrder10Cert1589.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1589 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1589 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1589 lpqOrder10Cert1589_valid x h

def lpqOrder10Cert1590 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4108,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 1, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1590_valid : lpqSparseCertificateCheck lpqOrder10Cert1590 = true := by
  decide +kernel

theorem lpqOrder10Cert1590_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1590 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1590_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1590.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1590 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1590 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1590 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1590 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1590 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1590 lpqOrder10Cert1590_semantic_valid) s

theorem lpqOrder10Cert1590_real_primal_bound (x : Fin lpqOrder10Cert1590.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1590 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1590 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1590 lpqOrder10Cert1590_valid x h

def lpqOrder10Cert1591 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4109,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1591_valid : lpqSparseCertificateCheck lpqOrder10Cert1591 = true := by
  decide +kernel

theorem lpqOrder10Cert1591_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1591 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1591_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1591.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1591 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1591 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1591 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1591 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1591 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1591 lpqOrder10Cert1591_semantic_valid) s

theorem lpqOrder10Cert1591_real_primal_bound (x : Fin lpqOrder10Cert1591.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1591 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1591 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1591 lpqOrder10Cert1591_valid x h

def lpqOrder10Cert1592 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4110,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1592_valid : lpqSparseCertificateCheck lpqOrder10Cert1592 = true := by
  decide +kernel

theorem lpqOrder10Cert1592_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1592 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1592_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1592.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1592 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1592 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1592 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1592 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1592 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1592 lpqOrder10Cert1592_semantic_valid) s

theorem lpqOrder10Cert1592_real_primal_bound (x : Fin lpqOrder10Cert1592.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1592 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1592 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1592 lpqOrder10Cert1592_valid x h

def lpqOrder10Cert1593 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4111,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 0, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1593_valid : lpqSparseCertificateCheck lpqOrder10Cert1593 = true := by
  decide +kernel

theorem lpqOrder10Cert1593_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1593 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1593_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1593.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1593 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1593 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1593 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1593 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1593 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1593 lpqOrder10Cert1593_semantic_valid) s

theorem lpqOrder10Cert1593_real_primal_bound (x : Fin lpqOrder10Cert1593.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1593 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1593 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1593 lpqOrder10Cert1593_valid x h

def lpqOrder10Cert1594 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4112,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1594_valid : lpqSparseCertificateCheck lpqOrder10Cert1594 = true := by
  decide +kernel

theorem lpqOrder10Cert1594_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1594 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1594_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1594.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1594 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1594 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1594 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1594 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1594 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1594 lpqOrder10Cert1594_semantic_valid) s

theorem lpqOrder10Cert1594_real_primal_bound (x : Fin lpqOrder10Cert1594.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1594 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1594 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1594 lpqOrder10Cert1594_valid x h

def lpqOrder10Cert1595 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4113,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 0, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 0, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1595_valid : lpqSparseCertificateCheck lpqOrder10Cert1595 = true := by
  decide +kernel

theorem lpqOrder10Cert1595_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1595 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1595_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1595.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1595 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1595 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1595 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1595 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1595 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1595 lpqOrder10Cert1595_semantic_valid) s

theorem lpqOrder10Cert1595_real_primal_bound (x : Fin lpqOrder10Cert1595.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1595 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1595 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1595 lpqOrder10Cert1595_valid x h

def lpqOrder10Cert1596 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4114,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 1, 6, 1, 7, 7, 9, 9, 1, 1, 0, 1, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 1, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 1, 7, 7, 7, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 7, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1596_valid : lpqSparseCertificateCheck lpqOrder10Cert1596 = true := by
  decide +kernel

theorem lpqOrder10Cert1596_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1596 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1596_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1596.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1596 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1596 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1596 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1596 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1596 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1596 lpqOrder10Cert1596_semantic_valid) s

theorem lpqOrder10Cert1596_real_primal_bound (x : Fin lpqOrder10Cert1596.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1596 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1596 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1596 lpqOrder10Cert1596_valid x h

def lpqOrder10Cert1597 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4115,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 1, 1, 0, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1597_valid : lpqSparseCertificateCheck lpqOrder10Cert1597 = true := by
  decide +kernel

theorem lpqOrder10Cert1597_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1597 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1597_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1597.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1597 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1597 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1597 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1597 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1597 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1597 lpqOrder10Cert1597_semantic_valid) s

theorem lpqOrder10Cert1597_real_primal_bound (x : Fin lpqOrder10Cert1597.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1597 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1597 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1597 lpqOrder10Cert1597_valid x h

def lpqOrder10Cert1598 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4117,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 0, 9, 6, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1598_valid : lpqSparseCertificateCheck lpqOrder10Cert1598 = true := by
  decide +kernel

theorem lpqOrder10Cert1598_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1598 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1598_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1598.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1598 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1598 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1598 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1598 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1598 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1598 lpqOrder10Cert1598_semantic_valid) s

theorem lpqOrder10Cert1598_real_primal_bound (x : Fin lpqOrder10Cert1598.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1598 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1598 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1598 lpqOrder10Cert1598_valid x h

def lpqOrder10Cert1599 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4118,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 1, 6, 1, 9, 7, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 8, 0, 2, 2, 2, 7, 6, 7, 3, 7, 8, 0, 3, 3, 2, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 1, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 6, 8, 8, 7, 8, 0, 0, 8, 2, 6, 9, 9, 7, 9, 9, 1, 2, 2, 9],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1599_valid : lpqSparseCertificateCheck lpqOrder10Cert1599 = true := by
  decide +kernel

theorem lpqOrder10Cert1599_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1599 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1599_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1599.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1599 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1599 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1599 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1599 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1599 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1599 lpqOrder10Cert1599_semantic_valid) s

theorem lpqOrder10Cert1599_real_primal_bound (x : Fin lpqOrder10Cert1599.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1599 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1599 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1599 lpqOrder10Cert1599_valid x h

def lpqOrder10Cert1600 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4119,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 9, 7, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 8, 0, 2, 2, 2, 7, 6, 7, 3, 7, 8, 0, 3, 3, 0, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1600_valid : lpqSparseCertificateCheck lpqOrder10Cert1600 = true := by
  decide +kernel

theorem lpqOrder10Cert1600_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1600 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1600_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1600.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1600 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1600 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1600 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1600 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1600 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1600 lpqOrder10Cert1600_semantic_valid) s

theorem lpqOrder10Cert1600_real_primal_bound (x : Fin lpqOrder10Cert1600.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1600 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1600 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1600 lpqOrder10Cert1600_valid x h

def lpqOrder10Cert1601 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4120,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 7, 7, 7, 8, 1, 0, 0, 0, 7, 6, 2, 7, 7, 8, 0, 2, 2, 2, 7, 6, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 8, 6, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1601_valid : lpqSparseCertificateCheck lpqOrder10Cert1601 = true := by
  decide +kernel

theorem lpqOrder10Cert1601_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1601 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1601_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1601.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1601 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1601 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1601 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1601 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1601 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1601 lpqOrder10Cert1601_semantic_valid) s

theorem lpqOrder10Cert1601_real_primal_bound (x : Fin lpqOrder10Cert1601.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1601 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1601 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1601 lpqOrder10Cert1601_valid x h

def lpqOrder10Cert1602 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4121,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 8, 0, 2, 2, 2, 7, 9, 7, 3, 7, 8, 0, 3, 3, 3, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 1, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 6, 8, 8, 7, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1602_valid : lpqSparseCertificateCheck lpqOrder10Cert1602 = true := by
  decide +kernel

theorem lpqOrder10Cert1602_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1602 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1602_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1602.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1602 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1602 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1602 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1602 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1602 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1602 lpqOrder10Cert1602_semantic_valid) s

theorem lpqOrder10Cert1602_real_primal_bound (x : Fin lpqOrder10Cert1602.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1602 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1602 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1602 lpqOrder10Cert1602_valid x h

def lpqOrder10Cert1603 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4122,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 8, 0, 2, 2, 2, 7, 9, 7, 3, 7, 8, 0, 3, 3, 3, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1603_valid : lpqSparseCertificateCheck lpqOrder10Cert1603 = true := by
  decide +kernel

theorem lpqOrder10Cert1603_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1603 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1603_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1603.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1603 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1603 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1603 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1603 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1603 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1603 lpqOrder10Cert1603_semantic_valid) s

theorem lpqOrder10Cert1603_real_primal_bound (x : Fin lpqOrder10Cert1603.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1603 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1603 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1603 lpqOrder10Cert1603_valid x h

def lpqOrder10Cert1604 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4124,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 3, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 1, 6, 1, 8, 8, 7, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 2, 6, 9, 9, 9, 7, 5, 1, 2, 1, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 1, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 8, 8, 8, 7, 9, 0, 0, 8, 1, 6, 9, 9, 9, 7, 9, 1, 2, 1, 9],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1604_valid : lpqSparseCertificateCheck lpqOrder10Cert1604 = true := by
  decide +kernel

theorem lpqOrder10Cert1604_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1604 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1604_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1604.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1604 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1604 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1604 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1604 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1604 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1604 lpqOrder10Cert1604_semantic_valid) s

theorem lpqOrder10Cert1604_real_primal_bound (x : Fin lpqOrder10Cert1604.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1604 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1604 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1604 lpqOrder10Cert1604_valid x h

def lpqOrder10Cert1605 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4125,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 2, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 6, 9, 9, 8, 9, 5, 1, 2, 1, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 1, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 8, 8, 8, 7, 9, 0, 0, 8, 1, 6, 9, 9, 8, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1605_valid : lpqSparseCertificateCheck lpqOrder10Cert1605 = true := by
  decide +kernel

theorem lpqOrder10Cert1605_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1605 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1605_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1605.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1605 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1605 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1605 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1605 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1605 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1605 lpqOrder10Cert1605_semantic_valid) s

theorem lpqOrder10Cert1605_real_primal_bound (x : Fin lpqOrder10Cert1605.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1605 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1605 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1605 lpqOrder10Cert1605_valid x h

def lpqOrder10Cert1606 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4126,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 2, 6, 9, 9, 9, 8, 5, 1, 2, 1, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 1, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 9, 9, 8, 9, 1, 2, 1, 9],
  demands := [(0, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1606_valid : lpqSparseCertificateCheck lpqOrder10Cert1606 = true := by
  decide +kernel

theorem lpqOrder10Cert1606_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1606 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1606_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1606.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1606 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1606 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1606 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1606 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1606 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1606 lpqOrder10Cert1606_semantic_valid) s

theorem lpqOrder10Cert1606_real_primal_bound (x : Fin lpqOrder10Cert1606.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1606 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1606 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1606 lpqOrder10Cert1606_valid x h

def lpqOrder10Cert1607 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4127,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 1, 6, 1, 8, 9, 9, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 3, 7, 9, 7, 3, 7, 9, 0, 3, 0, 3, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 1, 7, 6, 7, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 7, 7, 8, 0, 0, 8, 1, 6, 9, 8, 9, 9, 9, 1, 3, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1607_valid : lpqSparseCertificateCheck lpqOrder10Cert1607 = true := by
  decide +kernel

theorem lpqOrder10Cert1607_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1607 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1607_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1607.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1607 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1607 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1607 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1607 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1607 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1607 lpqOrder10Cert1607_semantic_valid) s

theorem lpqOrder10Cert1607_real_primal_bound (x : Fin lpqOrder10Cert1607.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1607 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1607 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1607 lpqOrder10Cert1607_valid x h

def lpqOrder10Cert1608 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4128,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 0, 7, 9, 7, 7, 4, 9, 0, 4, 2, 4, 9, 8, 8, 8, 9, 5, 1, 2, 5, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 8, 1, 2, 8, 1, 9, 9, 9, 7, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1608_valid : lpqSparseCertificateCheck lpqOrder10Cert1608 = true := by
  decide +kernel

theorem lpqOrder10Cert1608_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1608 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1608_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1608.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1608 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1608 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1608 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1608 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1608 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1608 lpqOrder10Cert1608_semantic_valid) s

theorem lpqOrder10Cert1608_real_primal_bound (x : Fin lpqOrder10Cert1608.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1608 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1608 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1608 lpqOrder10Cert1608_valid x h

def lpqOrder10Cert1609 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4129,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 7, 8, 1, 0, 1, 0, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 2, 4, 9, 8, 8, 8, 9, 5, 1, 2, 5, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 7, 8, 1, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1609_valid : lpqSparseCertificateCheck lpqOrder10Cert1609 = true := by
  decide +kernel

theorem lpqOrder10Cert1609_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1609 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1609_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1609.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1609 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1609 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1609 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1609 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1609 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1609 lpqOrder10Cert1609_semantic_valid) s

theorem lpqOrder10Cert1609_real_primal_bound (x : Fin lpqOrder10Cert1609.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1609 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1609 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1609 lpqOrder10Cert1609_valid x h

def lpqOrder10Cert1610 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4130,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 9, 7, 7, 4, 9, 0, 4, 2, 4, 9, 8, 8, 8, 9, 5, 1, 2, 5, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 8, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1610_valid : lpqSparseCertificateCheck lpqOrder10Cert1610 = true := by
  decide +kernel

theorem lpqOrder10Cert1610_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1610 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1610_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1610.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1610 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1610 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1610 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1610 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1610 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1610 lpqOrder10Cert1610_semantic_valid) s

theorem lpqOrder10Cert1610_real_primal_bound (x : Fin lpqOrder10Cert1610.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1610 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1610 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1610 lpqOrder10Cert1610_valid x h

def lpqOrder10Cert1611 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4132,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1611_valid : lpqSparseCertificateCheck lpqOrder10Cert1611 = true := by
  decide +kernel

theorem lpqOrder10Cert1611_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1611 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1611_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1611.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1611 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1611 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1611 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1611 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1611 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1611 lpqOrder10Cert1611_semantic_valid) s

theorem lpqOrder10Cert1611_real_primal_bound (x : Fin lpqOrder10Cert1611.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1611 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1611 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1611 lpqOrder10Cert1611_valid x h

def lpqOrder10Cert1612 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4133,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 8, 8, 7, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 8, 0, 4, 0, 0, 8, 8, 8, 8, 7, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1612_valid : lpqSparseCertificateCheck lpqOrder10Cert1612 = true := by
  decide +kernel

theorem lpqOrder10Cert1612_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1612 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1612_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1612.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1612 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1612 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1612 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1612 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1612 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1612 lpqOrder10Cert1612_semantic_valid) s

theorem lpqOrder10Cert1612_real_primal_bound (x : Fin lpqOrder10Cert1612.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1612 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1612 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1612 lpqOrder10Cert1612_valid x h

def lpqOrder10Cert1613 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4134,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 8, 8, 9, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 0, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1613_valid : lpqSparseCertificateCheck lpqOrder10Cert1613 = true := by
  decide +kernel

theorem lpqOrder10Cert1613_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1613 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1613_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1613.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1613 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1613 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1613 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1613 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1613 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1613 lpqOrder10Cert1613_semantic_valid) s

theorem lpqOrder10Cert1613_real_primal_bound (x : Fin lpqOrder10Cert1613.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1613 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1613 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1613 lpqOrder10Cert1613_valid x h

def lpqOrder10Cert1614 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4135,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 8, 8, 7, 8, 1, 0, 1, 0, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1614_valid : lpqSparseCertificateCheck lpqOrder10Cert1614 = true := by
  decide +kernel

theorem lpqOrder10Cert1614_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1614 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1614_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1614.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1614 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1614 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1614 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1614 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1614 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1614 lpqOrder10Cert1614_semantic_valid) s

theorem lpqOrder10Cert1614_real_primal_bound (x : Fin lpqOrder10Cert1614.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1614 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1614 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1614 lpqOrder10Cert1614_valid x h

def lpqOrder10Cert1615 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4136,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 1, 6, 1, 8, 8, 9, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 1, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 8, 8, 8, 7, 8, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1615_valid : lpqSparseCertificateCheck lpqOrder10Cert1615 = true := by
  decide +kernel

theorem lpqOrder10Cert1615_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1615 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1615_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1615.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1615 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1615 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1615 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1615 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1615 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1615 lpqOrder10Cert1615_semantic_valid) s

theorem lpqOrder10Cert1615_real_primal_bound (x : Fin lpqOrder10Cert1615.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1615 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1615 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1615 lpqOrder10Cert1615_valid x h

def lpqOrder10Cert1616 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4137,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 8, 8, 9, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 9, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1616_valid : lpqSparseCertificateCheck lpqOrder10Cert1616 = true := by
  decide +kernel

theorem lpqOrder10Cert1616_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1616 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1616_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1616.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1616 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1616 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1616 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1616 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1616 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1616 lpqOrder10Cert1616_semantic_valid) s

theorem lpqOrder10Cert1616_real_primal_bound (x : Fin lpqOrder10Cert1616.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1616 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1616 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1616 lpqOrder10Cert1616_valid x h

def lpqOrder10Cert1617 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4139,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 6, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1617_valid : lpqSparseCertificateCheck lpqOrder10Cert1617 = true := by
  decide +kernel

theorem lpqOrder10Cert1617_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1617 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1617_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1617.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1617 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1617 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1617 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1617 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1617 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1617 lpqOrder10Cert1617_semantic_valid) s

theorem lpqOrder10Cert1617_real_primal_bound (x : Fin lpqOrder10Cert1617.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1617 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1617 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1617 lpqOrder10Cert1617_valid x h

def lpqOrder10Cert1618 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4140,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 7, 7, 7, 8, 1, 0, 0, 0, 7, 6, 2, 7, 7, 8, 0, 2, 2, 2, 7, 6, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 8, 0, 4, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1618_valid : lpqSparseCertificateCheck lpqOrder10Cert1618 = true := by
  decide +kernel

theorem lpqOrder10Cert1618_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1618 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1618_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1618.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1618 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1618 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1618 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1618 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1618 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1618 lpqOrder10Cert1618_semantic_valid) s

theorem lpqOrder10Cert1618_real_primal_bound (x : Fin lpqOrder10Cert1618.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1618 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1618 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1618 lpqOrder10Cert1618_valid x h

def lpqOrder10Cert1619 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4141,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 8, 0, 2, 2, 2, 7, 9, 7, 3, 7, 8, 0, 3, 3, 3, 7, 9, 7, 7, 4, 8, 0, 4, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 1, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1619_valid : lpqSparseCertificateCheck lpqOrder10Cert1619 = true := by
  decide +kernel

theorem lpqOrder10Cert1619_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1619 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1619_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1619.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1619 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1619 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1619 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1619 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1619 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1619 lpqOrder10Cert1619_semantic_valid) s

theorem lpqOrder10Cert1619_real_primal_bound (x : Fin lpqOrder10Cert1619.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1619 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1619 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1619 lpqOrder10Cert1619_valid x h

def lpqOrder10Cert1620 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4142,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 8, 0, 2, 2, 2, 7, 9, 7, 3, 7, 8, 0, 3, 3, 3, 7, 9, 7, 7, 4, 8, 0, 4, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1620_valid : lpqSparseCertificateCheck lpqOrder10Cert1620 = true := by
  decide +kernel

theorem lpqOrder10Cert1620_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1620 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1620_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1620.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1620 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1620 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1620 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1620 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1620 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1620 lpqOrder10Cert1620_semantic_valid) s

theorem lpqOrder10Cert1620_real_primal_bound (x : Fin lpqOrder10Cert1620.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1620 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1620 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1620 lpqOrder10Cert1620_valid x h

def lpqOrder10Cert1621 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4144,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 1, 1, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 8, 7, 7, 4, 8, 0, 4, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 1, 1, 7, 6, 7, 7, 7, 8, 0, 7, 2, 2, 6, 8, 8, 8, 8, 8, 1, 2, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1621_valid : lpqSparseCertificateCheck lpqOrder10Cert1621 = true := by
  decide +kernel

theorem lpqOrder10Cert1621_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1621 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1621_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1621.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1621 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1621 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1621 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1621 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1621 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1621 lpqOrder10Cert1621_semantic_valid) s

theorem lpqOrder10Cert1621_real_primal_bound (x : Fin lpqOrder10Cert1621.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1621 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1621 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1621 lpqOrder10Cert1621_valid x h

def lpqOrder10Cert1622 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4145,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 8, 7, 7, 4, 8, 0, 4, 4, 4, 9, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 0, 7, 6, 7, 7, 7, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1622_valid : lpqSparseCertificateCheck lpqOrder10Cert1622 = true := by
  decide +kernel

theorem lpqOrder10Cert1622_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1622 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1622_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1622.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1622 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1622 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1622 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1622 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1622 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1622 lpqOrder10Cert1622_semantic_valid) s

theorem lpqOrder10Cert1622_real_primal_bound (x : Fin lpqOrder10Cert1622.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1622 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1622 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1622 lpqOrder10Cert1622_valid x h

def lpqOrder10Cert1623 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4146,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 8, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 6, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1623_valid : lpqSparseCertificateCheck lpqOrder10Cert1623 = true := by
  decide +kernel

theorem lpqOrder10Cert1623_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1623 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1623_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1623.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1623 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1623 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1623 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1623 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1623 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1623 lpqOrder10Cert1623_semantic_valid) s

theorem lpqOrder10Cert1623_real_primal_bound (x : Fin lpqOrder10Cert1623.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1623 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1623 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1623 lpqOrder10Cert1623_valid x h

def lpqOrder10Cert1624 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4152,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 7, 7, 7, 9, 1, 1, 1, 1, 7, 7, 2, 7, 7, 9, 0, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1624_valid : lpqSparseCertificateCheck lpqOrder10Cert1624 = true := by
  decide +kernel

theorem lpqOrder10Cert1624_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1624 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1624_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1624.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1624 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1624 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1624 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1624 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1624 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1624 lpqOrder10Cert1624_semantic_valid) s

theorem lpqOrder10Cert1624_real_primal_bound (x : Fin lpqOrder10Cert1624.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1624 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1624 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1624 lpqOrder10Cert1624_valid x h

def lpqOrder10Cert1625 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4153,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 7, 7, 7, 9, 1, 1, 1, 1, 7, 7, 2, 7, 7, 9, 0, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1625_valid : lpqSparseCertificateCheck lpqOrder10Cert1625 = true := by
  decide +kernel

theorem lpqOrder10Cert1625_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1625 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1625_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1625.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1625 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1625 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1625 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1625 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1625 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1625 lpqOrder10Cert1625_semantic_valid) s

theorem lpqOrder10Cert1625_real_primal_bound (x : Fin lpqOrder10Cert1625.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1625 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1625 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1625 lpqOrder10Cert1625_valid x h

def lpqOrder10Cert1626 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4154,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 7, 7, 7, 8, 1, 1, 1, 1, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 0, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1626_valid : lpqSparseCertificateCheck lpqOrder10Cert1626 = true := by
  decide +kernel

theorem lpqOrder10Cert1626_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1626 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1626_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1626.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1626 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1626 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1626 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1626 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1626 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1626 lpqOrder10Cert1626_semantic_valid) s

theorem lpqOrder10Cert1626_real_primal_bound (x : Fin lpqOrder10Cert1626.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1626 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1626 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1626 lpqOrder10Cert1626_valid x h

def lpqOrder10Cert1627 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4155,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 7, 7, 7, 8, 1, 1, 1, 1, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1627_valid : lpqSparseCertificateCheck lpqOrder10Cert1627 = true := by
  decide +kernel

theorem lpqOrder10Cert1627_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1627 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1627_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1627.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1627 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1627 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1627 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1627 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1627 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1627 lpqOrder10Cert1627_semantic_valid) s

theorem lpqOrder10Cert1627_real_primal_bound (x : Fin lpqOrder10Cert1627.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1627 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1627 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1627 lpqOrder10Cert1627_valid x h

def lpqOrder10Cert1628 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4156,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 7, 7, 7, 8, 1, 1, 1, 1, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1628_valid : lpqSparseCertificateCheck lpqOrder10Cert1628 = true := by
  decide +kernel

theorem lpqOrder10Cert1628_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1628 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1628_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1628.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1628 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1628 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1628 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1628 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1628 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1628 lpqOrder10Cert1628_semantic_valid) s

theorem lpqOrder10Cert1628_real_primal_bound (x : Fin lpqOrder10Cert1628.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1628 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1628 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1628 lpqOrder10Cert1628_valid x h

def lpqOrder10Cert1629 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4157,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 5, 3, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 2, 6, 1, 7, 7, 9, 9, 1, 1, 1, 2, 7, 7, 2, 7, 9, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 7, 7, 9, 9, 4, 9, 0, 2, 2, 4, 7, 7, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 2, 7, 7, 7, 7, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1629_valid : lpqSparseCertificateCheck lpqOrder10Cert1629 = true := by
  decide +kernel

theorem lpqOrder10Cert1629_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1629 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1629_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1629.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1629 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1629 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1629 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1629 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1629 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1629 lpqOrder10Cert1629_semantic_valid) s

theorem lpqOrder10Cert1629_real_primal_bound (x : Fin lpqOrder10Cert1629.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1629 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1629 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1629 lpqOrder10Cert1629_valid x h

def lpqOrder10Cert1630 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4158,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 7, 7, 8, 9, 1, 1, 1, 2, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 7, 7, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 7, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1630_valid : lpqSparseCertificateCheck lpqOrder10Cert1630 = true := by
  decide +kernel

theorem lpqOrder10Cert1630_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1630 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1630_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1630.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1630 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1630 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1630 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1630 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1630 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1630 lpqOrder10Cert1630_semantic_valid) s

theorem lpqOrder10Cert1630_real_primal_bound (x : Fin lpqOrder10Cert1630.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1630 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1630 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1630 lpqOrder10Cert1630_valid x h

def lpqOrder10Cert1631 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4159,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 2, 6, 1, 7, 7, 8, 9, 1, 1, 1, 2, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 7, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 2, 7, 7, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1631_valid : lpqSparseCertificateCheck lpqOrder10Cert1631 = true := by
  decide +kernel

theorem lpqOrder10Cert1631_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1631 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1631_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1631.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1631 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1631 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1631 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1631 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1631 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1631 lpqOrder10Cert1631_semantic_valid) s

theorem lpqOrder10Cert1631_real_primal_bound (x : Fin lpqOrder10Cert1631.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1631 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1631 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1631 lpqOrder10Cert1631_valid x h

end Erdos23
