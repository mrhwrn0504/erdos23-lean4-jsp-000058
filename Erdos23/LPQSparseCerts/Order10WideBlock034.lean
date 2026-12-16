module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1632 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4160,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 1, 2, 7, 7, 2, 7, 9, 9, 0, 2, 0, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 7, 7, 8, 8, 0, 0, 8, 4, 7, 7, 9, 9, 9, 9, 0, 2, 4, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1632_valid : lpqSparseCertificateCheck lpqOrder10Cert1632 = true := by
  decide +kernel

theorem lpqOrder10Cert1632_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1632 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1632_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1632.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1632 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1632 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1632 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1632 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1632 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1632 lpqOrder10Cert1632_semantic_valid) s

theorem lpqOrder10Cert1632_real_primal_bound (x : Fin lpqOrder10Cert1632.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1632 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1632 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1632 lpqOrder10Cert1632_valid x h

def lpqOrder10Cert1633 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4161,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 1, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1633_valid : lpqSparseCertificateCheck lpqOrder10Cert1633 = true := by
  decide +kernel

theorem lpqOrder10Cert1633_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1633 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1633_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1633.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1633 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1633 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1633 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1633 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1633 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1633 lpqOrder10Cert1633_semantic_valid) s

theorem lpqOrder10Cert1633_real_primal_bound (x : Fin lpqOrder10Cert1633.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1633 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1633 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1633 lpqOrder10Cert1633_valid x h

def lpqOrder10Cert1634 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4162,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 0, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1634_valid : lpqSparseCertificateCheck lpqOrder10Cert1634 = true := by
  decide +kernel

theorem lpqOrder10Cert1634_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1634 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1634_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1634.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1634 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1634 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1634 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1634 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1634 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1634 lpqOrder10Cert1634_semantic_valid) s

theorem lpqOrder10Cert1634_real_primal_bound (x : Fin lpqOrder10Cert1634.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1634 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1634 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1634 lpqOrder10Cert1634_valid x h

def lpqOrder10Cert1635 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4163,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 2, 6, 1, 7, 7, 8, 8, 1, 1, 1, 2, 7, 7, 2, 7, 8, 8, 0, 2, 2, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1635_valid : lpqSparseCertificateCheck lpqOrder10Cert1635 = true := by
  decide +kernel

theorem lpqOrder10Cert1635_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1635 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1635_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1635.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1635 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1635 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1635 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1635 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1635 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1635 lpqOrder10Cert1635_semantic_valid) s

theorem lpqOrder10Cert1635_real_primal_bound (x : Fin lpqOrder10Cert1635.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1635 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1635 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1635 lpqOrder10Cert1635_valid x h

def lpqOrder10Cert1636 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4165,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 2, 6, 1, 8, 8, 7, 9, 1, 0, 1, 2, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 2, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 8, 8, 8, 7, 9, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1636_valid : lpqSparseCertificateCheck lpqOrder10Cert1636 = true := by
  decide +kernel

theorem lpqOrder10Cert1636_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1636 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1636_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1636.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1636 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1636 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1636 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1636 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1636 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1636 lpqOrder10Cert1636_semantic_valid) s

theorem lpqOrder10Cert1636_real_primal_bound (x : Fin lpqOrder10Cert1636.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1636 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1636 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1636 lpqOrder10Cert1636_valid x h

def lpqOrder10Cert1637 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4166,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 4, 4, 6, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 4, 6, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 2, 6, 1, 7, 7, 7, 9, 1, 0, 0, 2, 7, 6, 2, 7, 7, 9, 0, 2, 2, 2, 7, 6, 7, 3, 7, 9, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 4, 4, 7, 6, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 2, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 7, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1637_valid : lpqSparseCertificateCheck lpqOrder10Cert1637 = true := by
  decide +kernel

theorem lpqOrder10Cert1637_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1637 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1637_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1637.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1637 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1637 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1637 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1637 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1637 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1637 lpqOrder10Cert1637_semantic_valid) s

theorem lpqOrder10Cert1637_real_primal_bound (x : Fin lpqOrder10Cert1637.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1637 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1637 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1637 lpqOrder10Cert1637_valid x h

def lpqOrder10Cert1638 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4167,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 1, 2, 6, 1, 8, 8, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 1, 2, 7, 6, 7, 7, 7, 9, 0, 7, 2, 2, 6, 8, 8, 8, 8, 9, 1, 2, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1638_valid : lpqSparseCertificateCheck lpqOrder10Cert1638 = true := by
  decide +kernel

theorem lpqOrder10Cert1638_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1638 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1638_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1638.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1638 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1638 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1638 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1638 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1638 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1638 lpqOrder10Cert1638_semantic_valid) s

theorem lpqOrder10Cert1638_real_primal_bound (x : Fin lpqOrder10Cert1638.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1638 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1638 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1638 lpqOrder10Cert1638_valid x h

def lpqOrder10Cert1639 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4168,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 2, 6, 1, 8, 8, 8, 9, 1, 0, 1, 2, 7, 8, 2, 7, 7, 9, 0, 2, 2, 2, 7, 8, 7, 3, 7, 9, 0, 3, 3, 3, 7, 8, 7, 7, 4, 9, 0, 4, 4, 4, 7, 8, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 2, 7, 6, 7, 7, 7, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1639_valid : lpqSparseCertificateCheck lpqOrder10Cert1639 = true := by
  decide +kernel

theorem lpqOrder10Cert1639_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1639 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1639_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1639.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1639 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1639 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1639 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1639 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1639 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1639 lpqOrder10Cert1639_semantic_valid) s

theorem lpqOrder10Cert1639_real_primal_bound (x : Fin lpqOrder10Cert1639.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1639 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1639 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1639 lpqOrder10Cert1639_valid x h

def lpqOrder10Cert1640 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4169,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 4, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 2, 6, 1, 8, 7, 7, 8, 1, 0, 1, 2, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 6, 7, 3, 7, 9, 0, 3, 0, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 2, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 8, 8, 7, 7, 8, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 3), (1, 4), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1640_valid : lpqSparseCertificateCheck lpqOrder10Cert1640 = true := by
  decide +kernel

theorem lpqOrder10Cert1640_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1640 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1640_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1640.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1640 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1640 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1640 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1640 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1640 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1640 lpqOrder10Cert1640_semantic_valid) s

theorem lpqOrder10Cert1640_real_primal_bound (x : Fin lpqOrder10Cert1640.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1640 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1640 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1640 lpqOrder10Cert1640_valid x h

def lpqOrder10Cert1641 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4170,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 2, 6, 1, 7, 7, 7, 8, 1, 0, 0, 2, 7, 6, 2, 7, 7, 8, 0, 2, 2, 2, 7, 6, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 8, 6, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 2, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 6, 8, 8, 7, 8, 0, 0, 8, 2, 7, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1641_valid : lpqSparseCertificateCheck lpqOrder10Cert1641 = true := by
  decide +kernel

theorem lpqOrder10Cert1641_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1641 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1641_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1641.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1641 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1641 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1641 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1641 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1641 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1641 lpqOrder10Cert1641_semantic_valid) s

theorem lpqOrder10Cert1641_real_primal_bound (x : Fin lpqOrder10Cert1641.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1641 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1641 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1641 lpqOrder10Cert1641_valid x h

def lpqOrder10Cert1642 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4171,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 1, 2, 6, 1, 8, 8, 7, 8, 1, 0, 1, 2, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 2, 4, 6, 8, 8, 8, 9, 5, 1, 2, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 1, 2, 7, 6, 7, 7, 7, 8, 0, 7, 2, 2, 6, 8, 8, 8, 7, 8, 1, 2, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 4), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1642_valid : lpqSparseCertificateCheck lpqOrder10Cert1642 = true := by
  decide +kernel

theorem lpqOrder10Cert1642_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1642 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1642_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1642.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1642 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1642 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1642 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1642 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1642 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1642 lpqOrder10Cert1642_semantic_valid) s

theorem lpqOrder10Cert1642_real_primal_bound (x : Fin lpqOrder10Cert1642.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1642 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1642 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1642 lpqOrder10Cert1642_valid x h

def lpqOrder10Cert1643 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4172,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 2, 6, 1, 8, 8, 7, 8, 1, 0, 1, 2, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 2, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 8, 8, 8, 7, 8, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 4), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1643_valid : lpqSparseCertificateCheck lpqOrder10Cert1643 = true := by
  decide +kernel

theorem lpqOrder10Cert1643_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1643 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1643_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1643.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1643 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1643 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1643 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1643 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1643 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1643 lpqOrder10Cert1643_semantic_valid) s

theorem lpqOrder10Cert1643_real_primal_bound (x : Fin lpqOrder10Cert1643.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1643 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1643 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1643 lpqOrder10Cert1643_valid x h

def lpqOrder10Cert1644 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4173,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 2, 6, 1, 7, 7, 7, 8, 1, 0, 0, 2, 7, 6, 2, 7, 7, 8, 0, 2, 2, 2, 7, 6, 7, 3, 7, 8, 0, 3, 3, 3, 7, 6, 7, 7, 4, 8, 0, 4, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 2, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 7, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1644_valid : lpqSparseCertificateCheck lpqOrder10Cert1644 = true := by
  decide +kernel

theorem lpqOrder10Cert1644_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1644 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1644_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1644.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1644 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1644 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1644 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1644 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1644 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1644 lpqOrder10Cert1644_semantic_valid) s

theorem lpqOrder10Cert1644_real_primal_bound (x : Fin lpqOrder10Cert1644.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1644 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1644 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1644 lpqOrder10Cert1644_valid x h

def lpqOrder10Cert1645 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4174,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 1, 2, 6, 1, 8, 8, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 8, 7, 7, 4, 8, 0, 4, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 1, 2, 7, 6, 7, 7, 7, 8, 0, 7, 2, 2, 6, 8, 8, 8, 8, 8, 1, 2, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1645_valid : lpqSparseCertificateCheck lpqOrder10Cert1645 = true := by
  decide +kernel

theorem lpqOrder10Cert1645_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1645 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1645_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1645.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1645 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1645 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1645 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1645 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1645 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1645 lpqOrder10Cert1645_semantic_valid) s

theorem lpqOrder10Cert1645_real_primal_bound (x : Fin lpqOrder10Cert1645.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1645 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1645 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1645 lpqOrder10Cert1645_valid x h

def lpqOrder10Cert1646 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4175,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 2, 6, 1, 8, 8, 8, 8, 1, 0, 1, 2, 7, 8, 2, 7, 7, 8, 0, 2, 2, 2, 7, 8, 7, 3, 7, 8, 0, 3, 3, 3, 7, 8, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 2, 7, 6, 7, 7, 7, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1646_valid : lpqSparseCertificateCheck lpqOrder10Cert1646 = true := by
  decide +kernel

theorem lpqOrder10Cert1646_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1646 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1646_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1646.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1646 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1646 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1646 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1646 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1646 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1646 lpqOrder10Cert1646_semantic_valid) s

theorem lpqOrder10Cert1646_real_primal_bound (x : Fin lpqOrder10Cert1646.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1646 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1646 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1646 lpqOrder10Cert1646_valid x h

def lpqOrder10Cert1647 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4177,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 2, 6, 1, 7, 7, 7, 9, 1, 1, 1, 2, 7, 7, 2, 7, 7, 9, 0, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 7, 7, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 2, 7, 7, 7, 7, 7, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1647_valid : lpqSparseCertificateCheck lpqOrder10Cert1647 = true := by
  decide +kernel

theorem lpqOrder10Cert1647_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1647 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1647_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1647.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1647 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1647 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1647 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1647 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1647 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1647 lpqOrder10Cert1647_semantic_valid) s

theorem lpqOrder10Cert1647_real_primal_bound (x : Fin lpqOrder10Cert1647.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1647 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1647 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1647 lpqOrder10Cert1647_valid x h

def lpqOrder10Cert1648 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4178,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 2, 6, 1, 7, 7, 7, 8, 1, 1, 1, 2, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 2, 7, 7, 7, 7, 7, 8, 0, 7, 0, 2, 8, 8, 8, 8, 7, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1648_valid : lpqSparseCertificateCheck lpqOrder10Cert1648 = true := by
  decide +kernel

theorem lpqOrder10Cert1648_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1648 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1648_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1648.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1648 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1648 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1648 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1648 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1648 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1648 lpqOrder10Cert1648_semantic_valid) s

theorem lpqOrder10Cert1648_real_primal_bound (x : Fin lpqOrder10Cert1648.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1648 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1648 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1648 lpqOrder10Cert1648_valid x h

def lpqOrder10Cert1649 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4179,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 0, 0, 6, 1, 8, 8, 8, 9, 1, 2, 1, 0, 8, 8, 2, 7, 7, 7, 0, 2, 2, 2, 8, 8, 7, 3, 7, 7, 0, 3, 3, 3, 8, 8, 7, 7, 4, 7, 0, 4, 4, 4, 9, 8, 7, 7, 7, 5, 0, 5, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 7, 0, 7, 2, 2, 8, 8, 8, 8, 8, 9, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1649_valid : lpqSparseCertificateCheck lpqOrder10Cert1649 = true := by
  decide +kernel

theorem lpqOrder10Cert1649_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1649 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1649_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1649.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1649 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1649 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1649 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1649 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1649 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1649 lpqOrder10Cert1649_semantic_valid) s

theorem lpqOrder10Cert1649_real_primal_bound (x : Fin lpqOrder10Cert1649.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1649 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1649 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1649 lpqOrder10Cert1649_valid x h

def lpqOrder10Cert1650 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4180,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 2, 6, 1, 7, 7, 7, 8, 1, 1, 1, 2, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 2, 7, 7, 7, 7, 7, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1650_valid : lpqSparseCertificateCheck lpqOrder10Cert1650 = true := by
  decide +kernel

theorem lpqOrder10Cert1650_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1650 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1650_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1650.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1650 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1650 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1650 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1650 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1650 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1650 lpqOrder10Cert1650_semantic_valid) s

theorem lpqOrder10Cert1650_real_primal_bound (x : Fin lpqOrder10Cert1650.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1650 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1650 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1650 lpqOrder10Cert1650_valid x h

def lpqOrder10Cert1651 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4181,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 5, 1, 3, 1, 4, 4, 2, 2, 2, 0, 5, 1, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 3, 3, 1, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 7, 0, 2, 0, 2, 6, 1, 8, 8, 7, 7, 1, 2, 1, 2, 8, 8, 2, 7, 7, 7, 0, 2, 2, 2, 8, 8, 7, 3, 7, 7, 0, 3, 3, 3, 8, 8, 7, 7, 4, 7, 0, 4, 2, 4, 8, 8, 7, 7, 7, 5, 0, 5, 2, 5, 6, 6, 8, 8, 7, 7, 6, 2, 0, 2, 8, 8, 7, 7, 7, 7, 0, 7, 2, 2, 8, 8, 8, 8, 7, 7, 0, 2, 8, 2, 8, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(350, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1651_valid : lpqSparseCertificateCheck lpqOrder10Cert1651 = true := by
  decide +kernel

theorem lpqOrder10Cert1651_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1651 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1651_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1651.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1651 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1651 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1651 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1651 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1651 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1651 lpqOrder10Cert1651_semantic_valid) s

theorem lpqOrder10Cert1651_real_primal_bound (x : Fin lpqOrder10Cert1651.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1651 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1651 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1651 lpqOrder10Cert1651_valid x h

def lpqOrder10Cert1652 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4182,
  edges := [(0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 4, 4, 4, 6, 1, 5, 3, 5, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 4, 6, 2, 2, 2, 0, 5, 1, 3, 1, 1, 1, 3, 3, 3, 5, 0, 4, 2, 4, 3, 5, 1, 1, 1, 1, 4, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 5, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 7, 0, 2, 0, 2, 6, 1, 8, 8, 8, 7, 1, 2, 0, 2, 8, 6, 2, 7, 7, 7, 0, 2, 2, 2, 8, 6, 7, 3, 7, 7, 0, 3, 3, 3, 8, 6, 7, 7, 4, 7, 0, 4, 4, 4, 8, 6, 7, 7, 7, 5, 0, 5, 2, 5, 6, 6, 8, 8, 8, 7, 6, 2, 0, 2, 8, 6, 7, 7, 7, 7, 0, 7, 2, 2, 8, 6, 8, 8, 8, 7, 0, 2, 8, 2, 8, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1652_valid : lpqSparseCertificateCheck lpqOrder10Cert1652 = true := by
  decide +kernel

theorem lpqOrder10Cert1652_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1652 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1652_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1652.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1652 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1652 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1652 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1652 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1652 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1652 lpqOrder10Cert1652_semantic_valid) s

theorem lpqOrder10Cert1652_real_primal_bound (x : Fin lpqOrder10Cert1652.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1652 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1652 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1652 lpqOrder10Cert1652_valid x h

def lpqOrder10Cert1653 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4183,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 2, 2, 2, 0, 5, 1, 3, 1, 1, 1, 3, 3, 3, 5, 0, 4, 2, 4, 3, 3, 1, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 7, 0, 2, 0, 2, 6, 1, 8, 8, 8, 7, 1, 2, 1, 2, 8, 8, 2, 7, 7, 7, 0, 2, 2, 2, 8, 8, 7, 3, 7, 7, 0, 3, 3, 3, 8, 8, 7, 7, 4, 7, 0, 4, 4, 4, 8, 8, 7, 7, 7, 5, 0, 5, 2, 5, 6, 6, 8, 8, 8, 7, 6, 2, 0, 2, 8, 8, 7, 7, 7, 7, 0, 7, 2, 2, 8, 8, 8, 8, 8, 7, 0, 2, 8, 2, 8, 8, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 5), (1, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1653_valid : lpqSparseCertificateCheck lpqOrder10Cert1653 = true := by
  decide +kernel

theorem lpqOrder10Cert1653_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1653 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1653_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1653.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1653 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1653 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1653 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1653 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1653 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1653 lpqOrder10Cert1653_semantic_valid) s

theorem lpqOrder10Cert1653_real_primal_bound (x : Fin lpqOrder10Cert1653.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1653 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1653 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1653 lpqOrder10Cert1653_valid x h

def lpqOrder10Cert1654 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4185,
  edges := [(0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 4, 4, 4, 4, 1, 5, 5, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 5, 1, 1, 1, 1, 4, 0, 2, 2, 3, 5, 1, 1, 1, 1, 4, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 0, 6, 1, 9, 9, 9, 9, 1, 2, 2, 0, 9, 6, 2, 7, 7, 7, 0, 2, 2, 2, 9, 6, 7, 3, 7, 7, 0, 3, 3, 3, 9, 6, 7, 7, 4, 7, 0, 4, 4, 4, 9, 6, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 0, 9, 6, 7, 7, 7, 7, 0, 7, 2, 2, 9, 6, 8, 8, 8, 8, 0, 2, 8, 2, 9, 6, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1654_valid : lpqSparseCertificateCheck lpqOrder10Cert1654 = true := by
  decide +kernel

theorem lpqOrder10Cert1654_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1654 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1654_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1654.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1654 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1654 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1654 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1654 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1654 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1654 lpqOrder10Cert1654_semantic_valid) s

theorem lpqOrder10Cert1654_real_primal_bound (x : Fin lpqOrder10Cert1654.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1654 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1654 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1654 lpqOrder10Cert1654_valid x h

def lpqOrder10Cert1655 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4186,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 3, 3, 1, 1, 1, 1, 4, 0, 2, 2, 3, 3, 1, 1, 1, 1, 4, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 0, 6, 1, 9, 9, 9, 9, 1, 2, 2, 1, 9, 9, 2, 7, 7, 7, 0, 2, 2, 2, 9, 9, 7, 3, 7, 7, 0, 3, 3, 3, 9, 9, 7, 7, 4, 7, 0, 4, 4, 4, 9, 9, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 0, 9, 9, 7, 7, 7, 7, 0, 7, 2, 2, 9, 9, 8, 8, 8, 8, 0, 2, 8, 2, 9, 9, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(6, 7), (6, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1655_valid : lpqSparseCertificateCheck lpqOrder10Cert1655 = true := by
  decide +kernel

theorem lpqOrder10Cert1655_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1655 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1655_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1655.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1655 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1655 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1655 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1655 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1655 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1655 lpqOrder10Cert1655_semantic_valid) s

theorem lpqOrder10Cert1655_real_primal_bound (x : Fin lpqOrder10Cert1655.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1655 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1655 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1655 lpqOrder10Cert1655_valid x h

def lpqOrder10Cert1656 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4187,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 4, 2, 2, 0, 3, 3, 3, 3, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 4, 4, 1, 1, 1, 1, 3, 0, 2, 2, 4, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 2, 2, 6, 6, 1, 9, 9, 9, 9, 1, 2, 2, 6, 6, 6, 2, 7, 7, 7, 9, 2, 2, 2, 6, 6, 7, 3, 7, 7, 9, 3, 3, 3, 6, 6, 7, 7, 4, 7, 9, 4, 4, 4, 6, 6, 7, 7, 7, 5, 9, 5, 5, 5, 6, 6, 9, 9, 9, 9, 6, 2, 2, 6, 6, 6, 7, 7, 7, 7, 9, 7, 2, 2, 6, 6, 8, 8, 8, 8, 9, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1656_valid : lpqSparseCertificateCheck lpqOrder10Cert1656 = true := by
  decide +kernel

theorem lpqOrder10Cert1656_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1656 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1656_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1656.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1656 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1656 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1656 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1656 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1656 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1656 lpqOrder10Cert1656_semantic_valid) s

theorem lpqOrder10Cert1656_real_primal_bound (x : Fin lpqOrder10Cert1656.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1656 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1656 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1656 lpqOrder10Cert1656_valid x h

def lpqOrder10Cert1657 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4188,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 1, 4, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 0, 6, 1, 8, 8, 8, 8, 1, 2, 0, 0, 8, 6, 2, 7, 7, 7, 0, 2, 2, 2, 8, 6, 7, 3, 7, 7, 0, 3, 3, 3, 8, 6, 7, 7, 4, 7, 0, 4, 4, 4, 8, 6, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 0, 8, 6, 7, 7, 7, 7, 0, 7, 2, 2, 8, 6, 8, 8, 8, 8, 0, 2, 8, 0, 9, 6, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1657_valid : lpqSparseCertificateCheck lpqOrder10Cert1657 = true := by
  decide +kernel

theorem lpqOrder10Cert1657_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1657 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1657_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1657.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1657 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1657 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1657 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1657 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1657 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1657 lpqOrder10Cert1657_semantic_valid) s

theorem lpqOrder10Cert1657_real_primal_bound (x : Fin lpqOrder10Cert1657.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1657 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1657 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1657 lpqOrder10Cert1657_valid x h

def lpqOrder10Cert1658 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4189,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 1, 4, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 1, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 7, 0, 2, 2, 2, 8, 9, 7, 3, 7, 7, 0, 3, 3, 3, 8, 9, 7, 7, 4, 7, 0, 4, 4, 4, 8, 9, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 1, 8, 9, 7, 7, 7, 7, 0, 7, 2, 2, 8, 6, 8, 8, 8, 8, 0, 2, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1658_valid : lpqSparseCertificateCheck lpqOrder10Cert1658 = true := by
  decide +kernel

theorem lpqOrder10Cert1658_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1658 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1658_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1658.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1658 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1658 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1658 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1658 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1658 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1658 lpqOrder10Cert1658_semantic_valid) s

theorem lpqOrder10Cert1658_real_primal_bound (x : Fin lpqOrder10Cert1658.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1658 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1658 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1658 lpqOrder10Cert1658_valid x h

def lpqOrder10Cert1659 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4190,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 1, 4, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 0, 6, 1, 9, 9, 9, 9, 1, 2, 0, 1, 8, 9, 2, 7, 7, 7, 0, 2, 2, 2, 8, 9, 7, 3, 7, 7, 0, 3, 3, 3, 8, 9, 7, 7, 4, 7, 0, 4, 4, 4, 8, 9, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 0, 8, 9, 7, 7, 7, 7, 0, 7, 2, 2, 8, 6, 8, 8, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1659_valid : lpqSparseCertificateCheck lpqOrder10Cert1659 = true := by
  decide +kernel

theorem lpqOrder10Cert1659_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1659 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1659_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1659.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1659 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1659 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1659 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1659 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1659 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1659 lpqOrder10Cert1659_semantic_valid) s

theorem lpqOrder10Cert1659_real_primal_bound (x : Fin lpqOrder10Cert1659.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1659 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1659 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1659 lpqOrder10Cert1659_valid x h

def lpqOrder10Cert1660 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4191,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 0, 0, 6, 1, 8, 8, 8, 8, 1, 2, 1, 1, 8, 8, 2, 7, 7, 7, 0, 2, 2, 2, 8, 8, 7, 3, 7, 7, 0, 3, 3, 3, 8, 8, 7, 7, 4, 7, 0, 4, 4, 4, 8, 8, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 0, 0, 8, 8, 7, 7, 7, 7, 0, 7, 2, 2, 8, 8, 8, 8, 8, 8, 0, 2, 8, 0, 9, 9, 9, 9, 9, 9, 0, 2, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1660_valid : lpqSparseCertificateCheck lpqOrder10Cert1660 = true := by
  decide +kernel

theorem lpqOrder10Cert1660_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1660 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1660_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1660.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1660 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1660 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1660 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1660 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1660 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1660 lpqOrder10Cert1660_semantic_valid) s

theorem lpqOrder10Cert1660_real_primal_bound (x : Fin lpqOrder10Cert1660.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1660 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1660 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1660 lpqOrder10Cert1660_valid x h

def lpqOrder10Cert1661 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4195,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 6, 6, 6, 1, 8, 8, 8, 8, 1, 2, 6, 6, 6, 6, 2, 7, 7, 7, 8, 2, 2, 2, 6, 6, 7, 3, 7, 7, 8, 3, 3, 3, 6, 6, 7, 7, 4, 7, 8, 4, 4, 4, 6, 6, 7, 7, 7, 5, 8, 5, 5, 5, 6, 6, 8, 8, 8, 8, 6, 2, 6, 6, 6, 6, 7, 7, 7, 7, 8, 7, 2, 2, 6, 6, 8, 8, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1661_valid : lpqSparseCertificateCheck lpqOrder10Cert1661 = true := by
  decide +kernel

theorem lpqOrder10Cert1661_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1661 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1661_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1661.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1661 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1661 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1661 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1661 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1661 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1661 lpqOrder10Cert1661_semantic_valid) s

theorem lpqOrder10Cert1661_real_primal_bound (x : Fin lpqOrder10Cert1661.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1661 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1661 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1661 lpqOrder10Cert1661_valid x h

def lpqOrder10Cert1662 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4196,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 0, 0, 0, 6, 1, 7, 7, 7, 9, 1, 1, 1, 0, 7, 7, 2, 7, 7, 9, 0, 2, 2, 2, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1662_valid : lpqSparseCertificateCheck lpqOrder10Cert1662 = true := by
  decide +kernel

theorem lpqOrder10Cert1662_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1662 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1662_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1662.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1662 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1662 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1662 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1662 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1662 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1662 lpqOrder10Cert1662_semantic_valid) s

theorem lpqOrder10Cert1662_real_primal_bound (x : Fin lpqOrder10Cert1662.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1662 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1662 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1662 lpqOrder10Cert1662_valid x h

def lpqOrder10Cert1663 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4197,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 7, 7, 7, 8, 1, 1, 1, 0, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1663_valid : lpqSparseCertificateCheck lpqOrder10Cert1663 = true := by
  decide +kernel

theorem lpqOrder10Cert1663_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1663 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1663_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1663.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1663 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1663 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1663 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1663 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1663 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1663 lpqOrder10Cert1663_semantic_valid) s

theorem lpqOrder10Cert1663_real_primal_bound (x : Fin lpqOrder10Cert1663.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1663 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1663 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1663 lpqOrder10Cert1663_valid x h

def lpqOrder10Cert1664 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4198,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 0, 0, 0, 6, 1, 7, 7, 7, 8, 1, 1, 1, 0, 7, 7, 2, 7, 7, 8, 0, 2, 2, 2, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 7, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1664_valid : lpqSparseCertificateCheck lpqOrder10Cert1664 = true := by
  decide +kernel

theorem lpqOrder10Cert1664_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1664 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1664_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1664.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1664 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1664 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1664 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1664 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1664 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1664 lpqOrder10Cert1664_semantic_valid) s

theorem lpqOrder10Cert1664_real_primal_bound (x : Fin lpqOrder10Cert1664.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1664 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1664 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1664 lpqOrder10Cert1664_valid x h

def lpqOrder10Cert1665 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4199,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 0, 0, 0, 6, 1, 8, 8, 8, 7, 1, 0, 1, 0, 7, 8, 2, 7, 7, 7, 0, 2, 2, 2, 7, 8, 7, 3, 7, 7, 0, 3, 3, 3, 7, 8, 7, 7, 4, 7, 0, 4, 4, 4, 7, 6, 7, 7, 7, 5, 0, 5, 0, 5, 6, 6, 7, 7, 7, 7, 6, 0, 0, 0, 7, 6, 7, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1665_valid : lpqSparseCertificateCheck lpqOrder10Cert1665 = true := by
  decide +kernel

theorem lpqOrder10Cert1665_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1665 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1665_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1665.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1665 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1665 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1665 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1665 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1665 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1665 lpqOrder10Cert1665_semantic_valid) s

theorem lpqOrder10Cert1665_real_primal_bound (x : Fin lpqOrder10Cert1665.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1665 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1665 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1665 lpqOrder10Cert1665_valid x h

def lpqOrder10Cert1666 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4200,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 0, 0, 0, 6, 1, 7, 7, 7, 7, 1, 0, 0, 0, 7, 6, 2, 7, 7, 7, 0, 2, 2, 2, 7, 6, 7, 3, 7, 7, 0, 3, 3, 3, 7, 6, 7, 7, 4, 7, 0, 4, 4, 4, 7, 6, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 7, 7, 7, 7, 6, 0, 0, 0, 7, 6, 7, 7, 7, 7, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1666_valid : lpqSparseCertificateCheck lpqOrder10Cert1666 = true := by
  decide +kernel

theorem lpqOrder10Cert1666_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1666 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1666_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1666.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1666 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1666 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1666 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1666 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1666 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1666 lpqOrder10Cert1666_semantic_valid) s

theorem lpqOrder10Cert1666_real_primal_bound (x : Fin lpqOrder10Cert1666.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1666 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1666 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1666 lpqOrder10Cert1666_valid x h

def lpqOrder10Cert1667 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4201,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 7, 0, 2, 2, 2, 7, 9, 7, 3, 7, 7, 0, 3, 3, 3, 7, 9, 7, 7, 4, 7, 0, 4, 4, 4, 7, 9, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 7, 7, 7, 7, 6, 0, 0, 1, 7, 6, 7, 7, 7, 7, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1667_valid : lpqSparseCertificateCheck lpqOrder10Cert1667 = true := by
  decide +kernel

theorem lpqOrder10Cert1667_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1667 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1667_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1667.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1667 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1667 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1667 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1667 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1667 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1667 lpqOrder10Cert1667_semantic_valid) s

theorem lpqOrder10Cert1667_real_primal_bound (x : Fin lpqOrder10Cert1667.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1667 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1667 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1667 lpqOrder10Cert1667_valid x h

def lpqOrder10Cert1668 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4202,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 7, 7, 7, 0, 2, 2, 2, 7, 9, 7, 3, 7, 7, 0, 3, 3, 3, 7, 9, 7, 7, 4, 7, 0, 4, 4, 4, 7, 9, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 7, 7, 7, 7, 6, 0, 0, 0, 7, 6, 7, 7, 7, 7, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1668_valid : lpqSparseCertificateCheck lpqOrder10Cert1668 = true := by
  decide +kernel

theorem lpqOrder10Cert1668_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1668 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1668_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1668.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1668 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1668 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1668 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1668 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1668 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1668 lpqOrder10Cert1668_semantic_valid) s

theorem lpqOrder10Cert1668_real_primal_bound (x : Fin lpqOrder10Cert1668.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1668 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1668 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1668 lpqOrder10Cert1668_valid x h

def lpqOrder10Cert1669 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4203,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 7, 7, 0, 2, 2, 2, 7, 8, 7, 3, 7, 7, 0, 3, 3, 3, 7, 8, 7, 7, 4, 7, 0, 4, 4, 4, 7, 9, 7, 7, 7, 5, 0, 5, 0, 5, 6, 6, 7, 7, 7, 7, 6, 0, 0, 1, 7, 6, 7, 7, 7, 7, 0, 7, 0, 2, 8, 8, 8, 8, 8, 7, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1669_valid : lpqSparseCertificateCheck lpqOrder10Cert1669 = true := by
  decide +kernel

theorem lpqOrder10Cert1669_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1669 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1669_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1669.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1669 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1669 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1669 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1669 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1669 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1669 lpqOrder10Cert1669_semantic_valid) s

theorem lpqOrder10Cert1669_real_primal_bound (x : Fin lpqOrder10Cert1669.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1669 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1669 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1669 lpqOrder10Cert1669_valid x h

def lpqOrder10Cert1670 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4204,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 1, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 7, 0, 2, 2, 2, 7, 8, 7, 3, 7, 7, 0, 3, 3, 3, 7, 8, 7, 7, 4, 7, 0, 4, 4, 4, 7, 8, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 7, 7, 7, 7, 6, 0, 1, 0, 7, 6, 7, 7, 7, 7, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1670_valid : lpqSparseCertificateCheck lpqOrder10Cert1670 = true := by
  decide +kernel

theorem lpqOrder10Cert1670_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1670 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1670_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1670.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1670 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1670 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1670 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1670 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1670 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1670 lpqOrder10Cert1670_semantic_valid) s

theorem lpqOrder10Cert1670_real_primal_bound (x : Fin lpqOrder10Cert1670.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1670 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1670 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1670 lpqOrder10Cert1670_valid x h

def lpqOrder10Cert1671 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4205,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 7, 7, 7, 0, 2, 2, 2, 7, 8, 7, 3, 7, 7, 0, 3, 3, 3, 7, 8, 7, 7, 4, 7, 0, 4, 4, 4, 7, 8, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 7, 7, 7, 7, 6, 0, 0, 0, 7, 6, 7, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1671_valid : lpqSparseCertificateCheck lpqOrder10Cert1671 = true := by
  decide +kernel

theorem lpqOrder10Cert1671_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1671 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1671_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1671.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1671 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1671 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1671 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1671 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1671 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1671 lpqOrder10Cert1671_semantic_valid) s

theorem lpqOrder10Cert1671_real_primal_bound (x : Fin lpqOrder10Cert1671.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1671 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1671 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1671 lpqOrder10Cert1671_valid x h

def lpqOrder10Cert1672 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4206,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 7, 0, 0, 0, 0, 6, 1, 7, 7, 7, 7, 1, 1, 1, 1, 7, 7, 2, 7, 7, 7, 0, 2, 2, 2, 7, 7, 7, 3, 7, 7, 0, 3, 3, 3, 7, 7, 7, 7, 4, 7, 0, 4, 4, 4, 7, 7, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 7, 7, 7, 7, 6, 0, 0, 0, 7, 7, 7, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1672_valid : lpqSparseCertificateCheck lpqOrder10Cert1672 = true := by
  decide +kernel

theorem lpqOrder10Cert1672_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1672 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1672_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1672.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1672 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1672 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1672 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1672 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1672 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1672 lpqOrder10Cert1672_semantic_valid) s

theorem lpqOrder10Cert1672_real_primal_bound (x : Fin lpqOrder10Cert1672.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1672 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1672 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1672 lpqOrder10Cert1672_valid x h

def lpqOrder10Cert1673 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4243,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 3, 3, 5, 5, 2, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 9, 0, 2, 2, 6, 8, 8, 8, 3, 9, 9, 0, 0, 3, 6, 6, 6, 7, 8, 4, 9, 9, 0, 0, 4, 6, 6, 7, 8, 9, 5, 9, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1673_valid : lpqSparseCertificateCheck lpqOrder10Cert1673 = true := by
  decide +kernel

theorem lpqOrder10Cert1673_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1673 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1673_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1673.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1673 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1673 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1673 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1673 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1673 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1673 lpqOrder10Cert1673_semantic_valid) s

theorem lpqOrder10Cert1673_real_primal_bound (x : Fin lpqOrder10Cert1673.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1673 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1673 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1673 lpqOrder10Cert1673_valid x h

def lpqOrder10Cert1674 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4250,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 5, 5, 3, 1, 4, 4, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 4, 2, 0, 3, 3, 2, 2, 4, 1, 1, 3, 1, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 6, 6, 1, 7, 8, 8, 9, 1, 1, 6, 6, 7, 7, 2, 8, 8, 9, 0, 2, 6, 6, 6, 6, 7, 3, 8, 9, 8, 0, 3, 3, 6, 6, 7, 8, 4, 9, 8, 0, 4, 4, 6, 6, 7, 9, 9, 5, 9, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 6, 7, 7, 7, 8, 8, 9, 0, 7, 6, 6, 6, 6, 7, 8, 8, 9, 8, 0, 8, 3, 6, 6, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1674_valid : lpqSparseCertificateCheck lpqOrder10Cert1674 = true := by
  decide +kernel

theorem lpqOrder10Cert1674_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1674 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1674_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1674.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1674 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1674 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1674 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1674 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1674 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1674 lpqOrder10Cert1674_semantic_valid) s

theorem lpqOrder10Cert1674_real_primal_bound (x : Fin lpqOrder10Cert1674.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1674 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1674 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1674 lpqOrder10Cert1674_valid x h

def lpqOrder10Cert1675 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4253,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 5, 5, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 9, 0, 2, 0, 7, 8, 8, 7, 3, 9, 9, 0, 0, 3, 6, 6, 6, 7, 8, 4, 9, 9, 9, 0, 4, 6, 6, 7, 8, 9, 5, 9, 9, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 7, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(2, 3), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1675_valid : lpqSparseCertificateCheck lpqOrder10Cert1675 = true := by
  decide +kernel

theorem lpqOrder10Cert1675_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1675 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1675_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1675.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1675 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1675 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1675 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1675 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1675 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1675 lpqOrder10Cert1675_semantic_valid) s

theorem lpqOrder10Cert1675_real_primal_bound (x : Fin lpqOrder10Cert1675.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1675 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1675 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1675 lpqOrder10Cert1675_valid x h

def lpqOrder10Cert1676 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4254,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 9, 0, 2, 2, 8, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 6, 8, 8, 4, 9, 9, 0, 9, 4, 6, 6, 8, 8, 9, 5, 9, 0, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1676_valid : lpqSparseCertificateCheck lpqOrder10Cert1676 = true := by
  decide +kernel

theorem lpqOrder10Cert1676_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1676 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1676_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1676.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1676 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1676 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1676 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1676 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1676 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1676 lpqOrder10Cert1676_semantic_valid) s

theorem lpqOrder10Cert1676_real_primal_bound (x : Fin lpqOrder10Cert1676.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1676 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1676 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1676 lpqOrder10Cert1676_valid x h

def lpqOrder10Cert1677 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4255,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 4, 2, 3, 1, 1, 1, 3, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 3, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 7, 6, 1, 7, 8, 8, 9, 1, 1, 6, 7, 7, 7, 2, 9, 9, 9, 0, 2, 6, 7, 6, 6, 7, 3, 8, 9, 8, 9, 3, 3, 6, 6, 7, 8, 4, 9, 8, 9, 4, 4, 7, 7, 7, 9, 9, 5, 8, 9, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 7, 7, 7, 7, 9, 9, 9, 0, 7, 6, 7, 6, 6, 7, 8, 8, 9, 8, 9, 8, 3, 7, 7, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(2, 8), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1677_valid : lpqSparseCertificateCheck lpqOrder10Cert1677 = true := by
  decide +kernel

theorem lpqOrder10Cert1677_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1677 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1677_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1677.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1677 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1677 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1677 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1677 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1677 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1677 lpqOrder10Cert1677_semantic_valid) s

theorem lpqOrder10Cert1677_real_primal_bound (x : Fin lpqOrder10Cert1677.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1677 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1677 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1677 lpqOrder10Cert1677_valid x h

def lpqOrder10Cert1678 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4257,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 5, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 4, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 0, 6, 6, 7, 6, 2, 9, 9, 8, 0, 2, 6, 7, 6, 6, 7, 3, 8, 8, 8, 9, 3, 3, 6, 6, 7, 8, 4, 8, 8, 9, 4, 4, 6, 6, 7, 8, 8, 5, 8, 9, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 6, 7, 9, 9, 8, 0, 7, 6, 7, 6, 6, 7, 8, 8, 8, 8, 9, 8, 3, 6, 6, 7, 9, 9, 8, 9, 9, 3, 9],
  demands := [(1, 2), (2, 8), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1678_valid : lpqSparseCertificateCheck lpqOrder10Cert1678 = true := by
  decide +kernel

theorem lpqOrder10Cert1678_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1678 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1678_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1678.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1678 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1678 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1678 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1678 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1678 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1678 lpqOrder10Cert1678_semantic_valid) s

theorem lpqOrder10Cert1678_real_primal_bound (x : Fin lpqOrder10Cert1678.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1678 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1678 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1678 lpqOrder10Cert1678_valid x h

def lpqOrder10Cert1679 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4258,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 3, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 6, 6, 1, 7, 8, 8, 9, 1, 1, 6, 6, 7, 7, 2, 9, 9, 9, 0, 2, 6, 7, 6, 6, 7, 3, 8, 9, 8, 9, 3, 3, 6, 6, 7, 8, 4, 9, 8, 9, 4, 4, 6, 6, 7, 9, 9, 5, 9, 9, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 6, 7, 7, 7, 9, 9, 9, 0, 7, 6, 7, 6, 6, 7, 8, 8, 9, 8, 9, 8, 3, 6, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(2, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1679_valid : lpqSparseCertificateCheck lpqOrder10Cert1679 = true := by
  decide +kernel

theorem lpqOrder10Cert1679_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1679 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1679_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1679.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1679 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1679 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1679 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1679 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1679 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1679 lpqOrder10Cert1679_semantic_valid) s

theorem lpqOrder10Cert1679_real_primal_bound (x : Fin lpqOrder10Cert1679.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1679 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1679 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1679 lpqOrder10Cert1679_valid x h

end Erdos23
