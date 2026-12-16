module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1680 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4308,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 3, 3, 5, 5, 2, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 7, 9, 9, 0, 2, 2, 6, 7, 8, 7, 3, 9, 9, 0, 3, 3, 6, 6, 6, 7, 7, 4, 9, 9, 0, 0, 4, 6, 6, 7, 7, 9, 5, 9, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 6, 7, 6, 7, 7, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1680_valid : lpqSparseCertificateCheck lpqOrder10Cert1680 = true := by
  decide +kernel

theorem lpqOrder10Cert1680_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1680 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1680_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1680.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1680 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1680 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1680 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1680 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1680 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1680 lpqOrder10Cert1680_semantic_valid) s

theorem lpqOrder10Cert1680_real_primal_bound (x : Fin lpqOrder10Cert1680.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1680 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1680 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1680 lpqOrder10Cert1680_valid x h

def lpqOrder10Cert1681 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4319,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (5, 8), (6, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 2, 1, 2, 0, 2, 4, 3, 3, 1, 3, 2, 1, 2, 2, 0, 2, 3, 3, 3, 1, 2, 1, 2, 4, 2, 0, 5, 5, 3, 1, 4, 3, 3, 3, 3, 5, 0, 2, 2, 4, 1, 2, 3, 3, 3, 5, 2, 0, 2, 4, 1, 2, 1, 1, 3, 3, 2, 2, 0, 2, 1, 2, 1, 3, 1, 1, 4, 4, 2, 0, 3, 2, 2, 2, 2, 4, 1, 1, 1, 3, 0, 1, 1, 1, 1, 3, 2, 2, 2, 2, 1, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 6, 0, 6, 1, 9, 7, 8, 8, 1, 0, 6, 1, 7, 9, 2, 7, 8, 8, 0, 2, 9, 2, 7, 6, 7, 3, 8, 8, 0, 3, 6, 0, 6, 6, 9, 7, 4, 8, 8, 0, 4, 8, 6, 6, 9, 7, 8, 5, 8, 0, 5, 8, 6, 6, 7, 7, 8, 8, 6, 0, 6, 0, 7, 6, 7, 7, 8, 8, 0, 7, 6, 0, 6, 6, 9, 7, 8, 8, 8, 0, 8, 8, 9, 9, 9, 7, 8, 8, 0, 0, 9, 9],
  demands := [(1, 3), (3, 8), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1681_valid : lpqSparseCertificateCheck lpqOrder10Cert1681 = true := by
  decide +kernel

theorem lpqOrder10Cert1681_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1681 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1681_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1681.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1681 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1681 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1681 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1681 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1681 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1681 lpqOrder10Cert1681_semantic_valid) s

theorem lpqOrder10Cert1681_real_primal_bound (x : Fin lpqOrder10Cert1681.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1681 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1681 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1681 lpqOrder10Cert1681_valid x h

def lpqOrder10Cert1682 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4320,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 2, 1, 2, 0, 4, 4, 3, 3, 1, 3, 2, 3, 2, 4, 0, 2, 3, 3, 3, 1, 2, 1, 2, 4, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 2, 3, 3, 3, 3, 2, 0, 2, 4, 1, 2, 1, 1, 3, 3, 2, 2, 0, 2, 1, 2, 1, 3, 1, 1, 4, 4, 2, 0, 3, 2, 2, 2, 2, 2, 1, 1, 1, 3, 0, 1, 1, 3, 1, 1, 2, 2, 2, 2, 1, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 6, 0, 6, 1, 7, 7, 8, 8, 1, 0, 6, 0, 7, 6, 2, 7, 8, 8, 0, 2, 9, 2, 7, 6, 7, 3, 8, 8, 0, 3, 9, 3, 6, 6, 9, 9, 4, 8, 8, 0, 4, 8, 6, 6, 9, 9, 8, 5, 8, 0, 5, 8, 6, 6, 7, 7, 8, 8, 6, 0, 6, 0, 7, 6, 7, 7, 8, 8, 0, 7, 6, 0, 6, 6, 9, 9, 8, 8, 8, 0, 8, 8, 9, 6, 9, 9, 8, 8, 0, 0, 9, 9],
  demands := [(1, 2), (1, 3), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(185, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1682_valid : lpqSparseCertificateCheck lpqOrder10Cert1682 = true := by
  decide +kernel

theorem lpqOrder10Cert1682_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1682 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1682_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1682.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1682 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1682 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1682 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1682 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1682 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1682 lpqOrder10Cert1682_semantic_valid) s

theorem lpqOrder10Cert1682_real_primal_bound (x : Fin lpqOrder10Cert1682.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1682 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1682 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1682 lpqOrder10Cert1682_valid x h

def lpqOrder10Cert1683 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4321,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 7, 9, 9, 0, 2, 2, 7, 7, 8, 7, 3, 9, 9, 0, 3, 3, 7, 6, 6, 7, 7, 4, 9, 9, 9, 1, 4, 6, 6, 7, 7, 9, 5, 9, 9, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 6, 7, 6, 7, 7, 9, 9, 0, 7, 2, 7, 6, 8, 8, 8, 9, 9, 1, 2, 8, 6, 6, 6, 7, 7, 9, 9, 9, 9, 1, 9],
  demands := [(4, 8), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1683_valid : lpqSparseCertificateCheck lpqOrder10Cert1683 = true := by
  decide +kernel

theorem lpqOrder10Cert1683_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1683 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1683_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1683.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1683 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1683 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1683 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1683 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1683 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1683 lpqOrder10Cert1683_semantic_valid) s

theorem lpqOrder10Cert1683_real_primal_bound (x : Fin lpqOrder10Cert1683.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1683 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1683 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1683 lpqOrder10Cert1683_valid x h

def lpqOrder10Cert1684 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4322,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 7, 9, 9, 0, 2, 2, 8, 7, 8, 7, 3, 9, 9, 0, 3, 3, 8, 6, 6, 8, 8, 4, 9, 9, 0, 9, 4, 6, 6, 8, 8, 9, 5, 9, 0, 9, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 6, 7, 6, 7, 7, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(4, 7), (5, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1684_valid : lpqSparseCertificateCheck lpqOrder10Cert1684 = true := by
  decide +kernel

theorem lpqOrder10Cert1684_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1684 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1684_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1684.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1684 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1684 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1684 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1684 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1684 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1684 lpqOrder10Cert1684_semantic_valid) s

theorem lpqOrder10Cert1684_real_primal_bound (x : Fin lpqOrder10Cert1684.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1684 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1684 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1684 lpqOrder10Cert1684_valid x h

def lpqOrder10Cert1685 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4324,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 4, 2, 4, 0, 2, 3, 3, 3, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 1, 1, 0, 8, 8, 2, 8, 9, 9, 0, 0, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 6, 9, 8, 4, 9, 0, 0, 0, 4, 9, 6, 9, 8, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 9, 9, 6, 0, 0, 0, 7, 7, 8, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1685_valid : lpqSparseCertificateCheck lpqOrder10Cert1685 = true := by
  decide +kernel

theorem lpqOrder10Cert1685_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1685 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1685_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1685.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1685 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1685 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1685 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1685 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1685 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1685 lpqOrder10Cert1685_semantic_valid) s

theorem lpqOrder10Cert1685_real_primal_bound (x : Fin lpqOrder10Cert1685.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1685 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1685 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1685 lpqOrder10Cert1685_valid x h

def lpqOrder10Cert1686 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4329,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 5, 5, 3, 1, 1, 4, 2, 2, 2, 0, 5, 5, 3, 1, 1, 4, 3, 3, 5, 5, 0, 2, 2, 4, 4, 1, 3, 3, 5, 5, 2, 0, 2, 4, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 4, 4, 2, 0, 2, 3, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 4, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 6, 6, 1, 7, 7, 9, 9, 1, 1, 1, 6, 7, 7, 2, 7, 9, 9, 0, 2, 2, 6, 7, 7, 7, 3, 9, 9, 0, 3, 3, 6, 6, 6, 7, 7, 4, 9, 9, 0, 0, 4, 6, 6, 7, 7, 9, 5, 9, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 9, 9, 0, 7, 0, 6, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 7, 9, 9, 9, 0, 0, 9],
  demands := [(2, 9), (3, 9), (4, 7), (4, 8), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1686_valid : lpqSparseCertificateCheck lpqOrder10Cert1686 = true := by
  decide +kernel

theorem lpqOrder10Cert1686_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1686 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1686_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1686.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1686 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1686 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1686 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1686 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1686 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1686 lpqOrder10Cert1686_semantic_valid) s

theorem lpqOrder10Cert1686_real_primal_bound (x : Fin lpqOrder10Cert1686.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1686 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1686 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1686 lpqOrder10Cert1686_valid x h

def lpqOrder10Cert1687 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4338,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 7, 8, 9, 9, 1, 1, 1, 6, 7, 7, 2, 8, 9, 9, 0, 2, 2, 7, 8, 8, 8, 3, 9, 9, 0, 0, 3, 6, 6, 6, 7, 8, 4, 9, 9, 9, 0, 4, 6, 6, 7, 8, 9, 5, 9, 9, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1687_valid : lpqSparseCertificateCheck lpqOrder10Cert1687 = true := by
  decide +kernel

theorem lpqOrder10Cert1687_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1687 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1687_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1687.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1687 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1687 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1687 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1687 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1687 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1687 lpqOrder10Cert1687_semantic_valid) s

theorem lpqOrder10Cert1687_real_primal_bound (x : Fin lpqOrder10Cert1687.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1687 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1687 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1687 lpqOrder10Cert1687_valid x h

def lpqOrder10Cert1688 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4339,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 7, 9, 9, 0, 2, 2, 7, 7, 8, 7, 3, 9, 9, 0, 3, 3, 7, 6, 6, 7, 7, 4, 9, 9, 9, 0, 4, 6, 6, 7, 7, 9, 5, 9, 9, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 6, 7, 6, 7, 7, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 7, 9, 9, 9, 9, 0, 9],
  demands := [(4, 8), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1688_valid : lpqSparseCertificateCheck lpqOrder10Cert1688 = true := by
  decide +kernel

theorem lpqOrder10Cert1688_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1688 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1688_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1688.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1688 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1688 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1688 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1688 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1688 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1688 lpqOrder10Cert1688_semantic_valid) s

theorem lpqOrder10Cert1688_real_primal_bound (x : Fin lpqOrder10Cert1688.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1688 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1688 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1688 lpqOrder10Cert1688_valid x h

def lpqOrder10Cert1689 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4340,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 6, 6, 1, 7, 7, 9, 9, 1, 1, 1, 6, 7, 7, 2, 7, 9, 9, 0, 2, 2, 7, 7, 7, 7, 3, 9, 9, 0, 3, 3, 7, 6, 6, 7, 7, 4, 9, 9, 9, 0, 4, 6, 6, 7, 7, 9, 5, 9, 9, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 6, 7, 7, 7, 7, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 7, 9, 9, 9, 9, 0, 9],
  demands := [(4, 8), (5, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1689_valid : lpqSparseCertificateCheck lpqOrder10Cert1689 = true := by
  decide +kernel

theorem lpqOrder10Cert1689_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1689 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1689_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1689.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1689 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1689 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1689 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1689 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1689 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1689 lpqOrder10Cert1689_semantic_valid) s

theorem lpqOrder10Cert1689_real_primal_bound (x : Fin lpqOrder10Cert1689.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1689 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1689 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1689 lpqOrder10Cert1689_valid x h

def lpqOrder10Cert1690 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4367,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 1, 6, 6, 7, 7, 2, 8, 8, 8, 0, 2, 7, 7, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 0, 7, 7, 7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 6, 6, 7, 9, 9, 8, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1690_valid : lpqSparseCertificateCheck lpqOrder10Cert1690 = true := by
  decide +kernel

theorem lpqOrder10Cert1690_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1690 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1690_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1690.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1690 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1690 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1690 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1690 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1690 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1690 lpqOrder10Cert1690_semantic_valid) s

theorem lpqOrder10Cert1690_real_primal_bound (x : Fin lpqOrder10Cert1690.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1690 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1690 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1690 lpqOrder10Cert1690_valid x h

def lpqOrder10Cert1691 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4373,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 7, 9, 9, 0, 2, 2, 7, 7, 8, 7, 3, 9, 9, 0, 3, 3, 7, 6, 6, 7, 7, 4, 9, 9, 9, 9, 4, 6, 6, 7, 7, 9, 5, 9, 9, 9, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 6, 7, 6, 7, 7, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 7, 7, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1691_valid : lpqSparseCertificateCheck lpqOrder10Cert1691 = true := by
  decide +kernel

theorem lpqOrder10Cert1691_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1691 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1691_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1691.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1691 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1691 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1691 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1691 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1691 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1691 lpqOrder10Cert1691_semantic_valid) s

theorem lpqOrder10Cert1691_real_primal_bound (x : Fin lpqOrder10Cert1691.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1691 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1691 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1691 lpqOrder10Cert1691_valid x h

def lpqOrder10Cert1692 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4438,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 5, 1, 4, 4, 2, 2, 0, 3, 3, 3, 5, 1, 4, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 5, 5, 2, 2, 2, 0, 4, 1, 1, 3, 1, 1, 2, 2, 2, 4, 0, 3, 3, 1, 4, 4, 1, 1, 1, 1, 3, 0, 2, 2, 4, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 7, 0, 2, 2, 6, 6, 1, 9, 9, 9, 7, 1, 2, 2, 6, 6, 6, 2, 7, 7, 7, 9, 2, 2, 2, 6, 6, 7, 3, 7, 7, 9, 3, 3, 3, 6, 6, 7, 7, 4, 7, 9, 4, 4, 4, 6, 6, 7, 7, 7, 5, 9, 5, 5, 2, 6, 6, 9, 9, 9, 7, 6, 2, 2, 6, 6, 6, 7, 7, 7, 7, 9, 7, 2, 2, 6, 6, 8, 8, 8, 8, 9, 2, 8, 2, 6, 6, 9, 9, 9, 7, 9, 2, 2, 9],
  demands := [(0, 7), (0, 8), (1, 7), (1, 8), (5, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1692_valid : lpqSparseCertificateCheck lpqOrder10Cert1692 = true := by
  decide +kernel

theorem lpqOrder10Cert1692_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1692 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1692_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1692.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1692 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1692 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1692 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1692 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1692 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1692 lpqOrder10Cert1692_semantic_valid) s

theorem lpqOrder10Cert1692_real_primal_bound (x : Fin lpqOrder10Cert1692.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1692 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1692 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1692 lpqOrder10Cert1692_valid x h

def lpqOrder10Cert1693 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4441,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 2, 6, 6, 6, 1, 8, 8, 8, 8, 1, 2, 6, 6, 6, 6, 2, 7, 7, 7, 8, 2, 2, 2, 6, 6, 7, 3, 7, 7, 8, 3, 3, 3, 6, 6, 7, 7, 4, 7, 8, 4, 4, 4, 6, 6, 7, 7, 7, 5, 8, 5, 5, 2, 6, 6, 8, 8, 8, 8, 6, 2, 6, 6, 6, 6, 7, 7, 7, 7, 8, 7, 2, 2, 6, 6, 8, 8, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 7, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1693_valid : lpqSparseCertificateCheck lpqOrder10Cert1693 = true := by
  decide +kernel

theorem lpqOrder10Cert1693_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1693 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1693_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1693.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1693 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1693 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1693 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1693 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1693 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1693 lpqOrder10Cert1693_semantic_valid) s

theorem lpqOrder10Cert1693_real_primal_bound (x : Fin lpqOrder10Cert1693.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1693 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1693 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1693 lpqOrder10Cert1693_valid x h

def lpqOrder10Cert1694 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4451,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (6, 7), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 3, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 6, 6, 6, 6, 1, 7, 7, 7, 8, 1, 6, 6, 6, 6, 6, 2, 7, 7, 8, 7, 2, 2, 2, 6, 6, 7, 3, 7, 8, 7, 3, 3, 3, 6, 6, 7, 7, 4, 8, 7, 4, 4, 4, 6, 6, 8, 8, 8, 5, 8, 2, 5, 2, 6, 6, 7, 7, 7, 8, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 7, 7, 2, 2, 6, 6, 8, 8, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 9, 8, 9, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1694_valid : lpqSparseCertificateCheck lpqOrder10Cert1694 = true := by
  decide +kernel

theorem lpqOrder10Cert1694_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1694 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1694_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1694.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1694 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1694 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1694 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1694 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1694 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1694 lpqOrder10Cert1694_semantic_valid) s

theorem lpqOrder10Cert1694_real_primal_bound (x : Fin lpqOrder10Cert1694.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1694 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1694 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1694 lpqOrder10Cert1694_valid x h

def lpqOrder10Cert1695 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4452,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 1, 6, 6, 7, 7, 2, 8, 8, 8, 0, 2, 7, 7, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 0, 7, 7, 7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 6, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1695_valid : lpqSparseCertificateCheck lpqOrder10Cert1695 = true := by
  decide +kernel

theorem lpqOrder10Cert1695_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1695 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1695_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1695.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1695 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1695 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1695 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1695 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1695 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1695 lpqOrder10Cert1695_semantic_valid) s

theorem lpqOrder10Cert1695_real_primal_bound (x : Fin lpqOrder10Cert1695.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1695 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1695 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1695 lpqOrder10Cert1695_valid x h

def lpqOrder10Cert1696 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4457,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 1, 1, 1, 3, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 6, 6, 6, 6, 1, 7, 7, 7, 8, 1, 6, 6, 6, 6, 6, 2, 7, 7, 8, 7, 2, 2, 2, 6, 6, 7, 3, 7, 8, 7, 3, 3, 3, 6, 6, 7, 7, 4, 8, 7, 4, 4, 2, 6, 6, 8, 8, 8, 5, 8, 2, 5, 5, 6, 6, 7, 7, 7, 8, 6, 6, 6, 6, 6, 6, 7, 7, 7, 8, 7, 7, 2, 2, 6, 6, 8, 8, 8, 8, 8, 2, 8, 2, 6, 6, 9, 9, 7, 9, 9, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1696_valid : lpqSparseCertificateCheck lpqOrder10Cert1696 = true := by
  decide +kernel

theorem lpqOrder10Cert1696_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1696 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1696_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1696.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1696 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1696 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1696 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1696 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1696 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1696 lpqOrder10Cert1696_semantic_valid) s

theorem lpqOrder10Cert1696_real_primal_bound (x : Fin lpqOrder10Cert1696.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1696 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1696 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1696 lpqOrder10Cert1696_valid x h

def lpqOrder10Cert1697 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4476,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 1, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 9, 9, 0, 0, 0, 0, 6, 1, 6, 9, 9, 9, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 2, 2, 0, 9, 9, 6, 3, 9, 9, 0, 0, 0, 3, 9, 9, 6, 9, 4, 9, 0, 0, 0, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 9, 9, 9, 6, 0, 0, 0, 7, 7, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1697_valid : lpqSparseCertificateCheck lpqOrder10Cert1697 = true := by
  decide +kernel

theorem lpqOrder10Cert1697_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1697 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1697_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1697.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1697 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1697 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1697 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1697 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1697 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1697 lpqOrder10Cert1697_semantic_valid) s

theorem lpqOrder10Cert1697_real_primal_bound (x : Fin lpqOrder10Cert1697.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1697 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1697 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1697 lpqOrder10Cert1697_valid x h

def lpqOrder10Cert1698 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4477,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 9, 9, 9, 0, 0, 0, 0, 6, 1, 6, 9, 9, 9, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 2, 2, 2, 9, 9, 9, 3, 9, 9, 0, 0, 0, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 9, 9, 9, 6, 0, 0, 0, 7, 7, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1698_valid : lpqSparseCertificateCheck lpqOrder10Cert1698 = true := by
  decide +kernel

theorem lpqOrder10Cert1698_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1698 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1698_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1698.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1698 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1698 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1698 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1698 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1698 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1698 lpqOrder10Cert1698_semantic_valid) s

theorem lpqOrder10Cert1698_real_primal_bound (x : Fin lpqOrder10Cert1698.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1698 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1698 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1698 lpqOrder10Cert1698_valid x h

def lpqOrder10Cert1699 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4481,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 0, 0, 0, 6, 1, 6, 8, 9, 9, 1, 1, 1, 1, 6, 6, 2, 8, 9, 9, 2, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 9, 8, 4, 9, 0, 0, 0, 4, 9, 9, 9, 8, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1699_valid : lpqSparseCertificateCheck lpqOrder10Cert1699 = true := by
  decide +kernel

theorem lpqOrder10Cert1699_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1699 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1699_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1699.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1699 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1699 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1699 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1699 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1699 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1699 lpqOrder10Cert1699_semantic_valid) s

theorem lpqOrder10Cert1699_real_primal_bound (x : Fin lpqOrder10Cert1699.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1699 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1699 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1699 lpqOrder10Cert1699_valid x h

def lpqOrder10Cert1700 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4482,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 0, 0, 0, 6, 1, 6, 8, 9, 9, 1, 1, 1, 1, 6, 6, 2, 8, 9, 9, 2, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 9, 6, 9, 4, 9, 0, 0, 0, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1700_valid : lpqSparseCertificateCheck lpqOrder10Cert1700 = true := by
  decide +kernel

theorem lpqOrder10Cert1700_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1700 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1700_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1700.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1700 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1700 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1700 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1700 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1700 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1700 lpqOrder10Cert1700_semantic_valid) s

theorem lpqOrder10Cert1700_real_primal_bound (x : Fin lpqOrder10Cert1700.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1700 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1700 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1700 lpqOrder10Cert1700_valid x h

def lpqOrder10Cert1701 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4483,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 0, 0, 0, 6, 1, 6, 8, 9, 9, 1, 1, 1, 1, 6, 6, 2, 8, 9, 9, 2, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1701_valid : lpqSparseCertificateCheck lpqOrder10Cert1701 = true := by
  decide +kernel

theorem lpqOrder10Cert1701_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1701 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1701_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1701.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1701 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1701 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1701 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1701 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1701 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1701 lpqOrder10Cert1701_semantic_valid) s

theorem lpqOrder10Cert1701_real_primal_bound (x : Fin lpqOrder10Cert1701.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1701 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1701 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1701 lpqOrder10Cert1701_valid x h

def lpqOrder10Cert1702 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4485,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (6, 7), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 5, 1, 2, 4, 2, 2, 0, 3, 3, 3, 5, 1, 2, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 5, 5, 2, 2, 2, 0, 4, 3, 1, 3, 1, 1, 2, 2, 2, 4, 0, 1, 3, 1, 2, 2, 1, 1, 1, 3, 1, 0, 2, 2, 4, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 8, 0, 6, 2, 6, 6, 1, 7, 7, 7, 8, 1, 6, 2, 6, 6, 6, 2, 7, 7, 8, 7, 2, 2, 2, 6, 6, 7, 3, 7, 8, 7, 3, 3, 3, 6, 6, 7, 7, 4, 8, 7, 4, 4, 4, 6, 6, 8, 8, 8, 5, 7, 2, 5, 2, 6, 6, 7, 7, 7, 8, 6, 6, 2, 6, 6, 6, 7, 7, 7, 8, 7, 7, 2, 2, 6, 6, 8, 8, 8, 8, 7, 2, 8, 2, 6, 6, 9, 9, 9, 8, 9, 2, 2, 9],
  demands := [(0, 8), (1, 8), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(478, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1702_valid : lpqSparseCertificateCheck lpqOrder10Cert1702 = true := by
  decide +kernel

theorem lpqOrder10Cert1702_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1702 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1702_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1702.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1702 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1702 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1702 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1702 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1702 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1702 lpqOrder10Cert1702_semantic_valid) s

theorem lpqOrder10Cert1702_real_primal_bound (x : Fin lpqOrder10Cert1702.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1702 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1702 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1702 lpqOrder10Cert1702_valid x h

def lpqOrder10Cert1703 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4491,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 0, 0, 0, 6, 1, 6, 8, 9, 9, 1, 1, 1, 0, 6, 6, 2, 8, 9, 9, 2, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 6, 6, 8, 4, 9, 0, 0, 0, 4, 9, 6, 6, 8, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 6, 8, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1703_valid : lpqSparseCertificateCheck lpqOrder10Cert1703 = true := by
  decide +kernel

theorem lpqOrder10Cert1703_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1703 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1703_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1703.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1703 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1703 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1703 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1703 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1703 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1703 lpqOrder10Cert1703_semantic_valid) s

theorem lpqOrder10Cert1703_real_primal_bound (x : Fin lpqOrder10Cert1703.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1703 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1703 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1703 lpqOrder10Cert1703_valid x h

def lpqOrder10Cert1704 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4492,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 2, 0, 0, 8, 8, 6, 3, 8, 9, 0, 0, 3, 3, 8, 8, 6, 8, 4, 9, 0, 0, 4, 0, 9, 6, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1704_valid : lpqSparseCertificateCheck lpqOrder10Cert1704 = true := by
  decide +kernel

theorem lpqOrder10Cert1704_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1704 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1704_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1704.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1704 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1704 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1704 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1704 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1704 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1704 lpqOrder10Cert1704_semantic_valid) s

theorem lpqOrder10Cert1704_real_primal_bound (x : Fin lpqOrder10Cert1704.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1704 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1704 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1704 lpqOrder10Cert1704_valid x h

def lpqOrder10Cert1705 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4493,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 2, 6, 1, 6, 8, 8, 9, 1, 1, 1, 2, 6, 6, 2, 9, 8, 9, 2, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 6, 8, 4, 9, 0, 0, 4, 3, 6, 6, 9, 9, 8, 5, 2, 2, 3, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 6, 8, 8, 9, 0, 0, 8, 3, 6, 6, 9, 9, 8, 9, 2, 2, 3, 9],
  demands := [(0, 5), (1, 5), (2, 4), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1705_valid : lpqSparseCertificateCheck lpqOrder10Cert1705 = true := by
  decide +kernel

theorem lpqOrder10Cert1705_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1705 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1705_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1705.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1705 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1705 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1705 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1705 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1705 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1705 lpqOrder10Cert1705_semantic_valid) s

theorem lpqOrder10Cert1705_real_primal_bound (x : Fin lpqOrder10Cert1705.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1705 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1705 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1705 lpqOrder10Cert1705_valid x h

def lpqOrder10Cert1706 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4494,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1706_valid : lpqSparseCertificateCheck lpqOrder10Cert1706 = true := by
  decide +kernel

theorem lpqOrder10Cert1706_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1706 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1706_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1706.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1706 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1706 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1706 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1706 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1706 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1706 lpqOrder10Cert1706_semantic_valid) s

theorem lpqOrder10Cert1706_real_primal_bound (x : Fin lpqOrder10Cert1706.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1706 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1706 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1706 lpqOrder10Cert1706_valid x h

def lpqOrder10Cert1707 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4495,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 0, 0, 6, 6, 2, 8, 8, 8, 2, 2, 0, 0, 8, 6, 6, 3, 8, 8, 0, 0, 3, 3, 8, 6, 6, 8, 4, 8, 0, 0, 4, 4, 8, 6, 6, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1707_valid : lpqSparseCertificateCheck lpqOrder10Cert1707 = true := by
  decide +kernel

theorem lpqOrder10Cert1707_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1707 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1707_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1707.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1707 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1707 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1707 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1707 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1707 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1707 lpqOrder10Cert1707_semantic_valid) s

theorem lpqOrder10Cert1707_real_primal_bound (x : Fin lpqOrder10Cert1707.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1707 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1707 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1707 lpqOrder10Cert1707_valid x h

def lpqOrder10Cert1708 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4496,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 1, 6, 1, 6, 9, 9, 8, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 2, 0, 1, 8, 9, 6, 3, 8, 8, 0, 0, 3, 3, 8, 9, 6, 8, 4, 8, 0, 0, 4, 4, 8, 6, 6, 8, 8, 5, 0, 0, 5, 3, 6, 6, 6, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 6, 8, 8, 8, 0, 0, 8, 3, 6, 9, 6, 9, 9, 8, 1, 1, 3, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1708_valid : lpqSparseCertificateCheck lpqOrder10Cert1708 = true := by
  decide +kernel

theorem lpqOrder10Cert1708_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1708 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1708_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1708.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1708 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1708 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1708 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1708 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1708 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1708 lpqOrder10Cert1708_semantic_valid) s

theorem lpqOrder10Cert1708_real_primal_bound (x : Fin lpqOrder10Cert1708.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1708 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1708 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1708 lpqOrder10Cert1708_valid x h

def lpqOrder10Cert1709 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4497,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 0, 6, 6, 2, 8, 8, 8, 2, 2, 0, 0, 8, 8, 6, 3, 8, 8, 0, 0, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1709_valid : lpqSparseCertificateCheck lpqOrder10Cert1709 = true := by
  decide +kernel

theorem lpqOrder10Cert1709_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1709 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1709_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1709.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1709 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1709 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1709 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1709 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1709 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1709 lpqOrder10Cert1709_semantic_valid) s

theorem lpqOrder10Cert1709_real_primal_bound (x : Fin lpqOrder10Cert1709.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1709 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1709 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1709 lpqOrder10Cert1709_valid x h

def lpqOrder10Cert1710 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4498,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 2, 6, 1, 6, 8, 8, 8, 1, 1, 1, 2, 6, 6, 2, 9, 9, 8, 2, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 3, 6, 6, 6, 8, 8, 8, 6, 0, 0, 2, 7, 7, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 6, 8, 8, 8, 0, 0, 8, 3, 6, 6, 9, 9, 9, 8, 2, 2, 3, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1710_valid : lpqSparseCertificateCheck lpqOrder10Cert1710 = true := by
  decide +kernel

theorem lpqOrder10Cert1710_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1710 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1710_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1710.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1710 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1710 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1710 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1710 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1710 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1710 lpqOrder10Cert1710_semantic_valid) s

theorem lpqOrder10Cert1710_real_primal_bound (x : Fin lpqOrder10Cert1710.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1710 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1710 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1710 lpqOrder10Cert1710_valid x h

def lpqOrder10Cert1711 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4499,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 0, 6, 6, 2, 8, 8, 8, 2, 2, 2, 0, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1711_valid : lpqSparseCertificateCheck lpqOrder10Cert1711 = true := by
  decide +kernel

theorem lpqOrder10Cert1711_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1711 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1711_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1711.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1711 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1711 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1711 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1711 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1711 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1711 lpqOrder10Cert1711_semantic_valid) s

theorem lpqOrder10Cert1711_real_primal_bound (x : Fin lpqOrder10Cert1711.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1711 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1711 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1711 lpqOrder10Cert1711_valid x h

def lpqOrder10Cert1712 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4505,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 9, 0, 0, 0, 0, 7, 1, 7, 7, 9, 9, 0, 1, 1, 1, 7, 7, 2, 7, 9, 9, 0, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 3, 0, 9, 9, 7, 7, 4, 9, 0, 0, 0, 4, 9, 9, 7, 7, 9, 5, 0, 0, 0, 5, 6, 7, 7, 7, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1712_valid : lpqSparseCertificateCheck lpqOrder10Cert1712 = true := by
  decide +kernel

theorem lpqOrder10Cert1712_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1712 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1712_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1712.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1712 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1712 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1712 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1712 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1712 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1712 lpqOrder10Cert1712_semantic_valid) s

theorem lpqOrder10Cert1712_real_primal_bound (x : Fin lpqOrder10Cert1712.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1712 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1712 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1712 lpqOrder10Cert1712_valid x h

def lpqOrder10Cert1713 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4507,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 9, 8, 9, 2, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 6, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1713_valid : lpqSparseCertificateCheck lpqOrder10Cert1713 = true := by
  decide +kernel

theorem lpqOrder10Cert1713_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1713 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1713_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1713.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1713 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1713 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1713 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1713 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1713 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1713 lpqOrder10Cert1713_semantic_valid) s

theorem lpqOrder10Cert1713_real_primal_bound (x : Fin lpqOrder10Cert1713.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1713 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1713 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1713 lpqOrder10Cert1713_valid x h

def lpqOrder10Cert1714 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4508,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 2, 0, 0, 8, 8, 6, 3, 8, 9, 0, 0, 3, 3, 8, 8, 6, 8, 4, 9, 0, 0, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1714_valid : lpqSparseCertificateCheck lpqOrder10Cert1714 = true := by
  decide +kernel

theorem lpqOrder10Cert1714_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1714 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1714_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1714.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1714 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1714 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1714 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1714 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1714 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1714 lpqOrder10Cert1714_semantic_valid) s

theorem lpqOrder10Cert1714_real_primal_bound (x : Fin lpqOrder10Cert1714.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1714 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1714 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1714 lpqOrder10Cert1714_valid x h

def lpqOrder10Cert1715 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4509,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 0, 6, 6, 2, 9, 9, 9, 2, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1715_valid : lpqSparseCertificateCheck lpqOrder10Cert1715 = true := by
  decide +kernel

theorem lpqOrder10Cert1715_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1715 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1715_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1715.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1715 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1715 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1715 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1715 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1715 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1715 lpqOrder10Cert1715_semantic_valid) s

theorem lpqOrder10Cert1715_real_primal_bound (x : Fin lpqOrder10Cert1715.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1715 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1715 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1715 lpqOrder10Cert1715_valid x h

def lpqOrder10Cert1716 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4510,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1716_valid : lpqSparseCertificateCheck lpqOrder10Cert1716 = true := by
  decide +kernel

theorem lpqOrder10Cert1716_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1716 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1716_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1716.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1716 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1716 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1716 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1716 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1716 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1716 lpqOrder10Cert1716_semantic_valid) s

theorem lpqOrder10Cert1716_real_primal_bound (x : Fin lpqOrder10Cert1716.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1716 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1716 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1716 lpqOrder10Cert1716_valid x h

def lpqOrder10Cert1717 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4515,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1717_valid : lpqSparseCertificateCheck lpqOrder10Cert1717 = true := by
  decide +kernel

theorem lpqOrder10Cert1717_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1717 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1717_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1717.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1717 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1717 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1717 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1717 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1717 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1717 lpqOrder10Cert1717_semantic_valid) s

theorem lpqOrder10Cert1717_real_primal_bound (x : Fin lpqOrder10Cert1717.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1717 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1717 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1717 lpqOrder10Cert1717_valid x h

def lpqOrder10Cert1718 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4516,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 2, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1718_valid : lpqSparseCertificateCheck lpqOrder10Cert1718 = true := by
  decide +kernel

theorem lpqOrder10Cert1718_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1718 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1718_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1718.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1718 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1718 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1718 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1718 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1718 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1718 lpqOrder10Cert1718_semantic_valid) s

theorem lpqOrder10Cert1718_real_primal_bound (x : Fin lpqOrder10Cert1718.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1718 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1718 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1718 lpqOrder10Cert1718_valid x h

def lpqOrder10Cert1719 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4517,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 2, 6, 1, 6, 8, 8, 9, 1, 1, 1, 2, 6, 6, 2, 9, 9, 9, 2, 2, 0, 2, 8, 8, 9, 3, 8, 9, 0, 0, 3, 3, 8, 8, 9, 8, 4, 9, 0, 0, 4, 4, 6, 6, 9, 9, 9, 5, 2, 2, 3, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 2, 7, 7, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 6, 8, 8, 9, 0, 0, 8, 3, 6, 6, 9, 9, 9, 9, 2, 2, 3, 9],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1719_valid : lpqSparseCertificateCheck lpqOrder10Cert1719 = true := by
  decide +kernel

theorem lpqOrder10Cert1719_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1719 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1719_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1719.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1719 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1719 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1719 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1719 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1719 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1719 lpqOrder10Cert1719_semantic_valid) s

theorem lpqOrder10Cert1719_real_primal_bound (x : Fin lpqOrder10Cert1719.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1719 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1719 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1719 lpqOrder10Cert1719_valid x h

def lpqOrder10Cert1720 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4518,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1720_valid : lpqSparseCertificateCheck lpqOrder10Cert1720 = true := by
  decide +kernel

theorem lpqOrder10Cert1720_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1720 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1720_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1720.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1720 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1720 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1720 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1720 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1720 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1720 lpqOrder10Cert1720_semantic_valid) s

theorem lpqOrder10Cert1720_real_primal_bound (x : Fin lpqOrder10Cert1720.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1720 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1720 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1720 lpqOrder10Cert1720_valid x h

def lpqOrder10Cert1721 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4519,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 1, 6, 1, 6, 9, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 2, 0, 1, 8, 9, 6, 3, 8, 8, 0, 0, 3, 3, 8, 9, 6, 8, 4, 8, 0, 0, 4, 4, 8, 9, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 6, 8, 8, 8, 0, 0, 8, 3, 6, 9, 6, 9, 9, 9, 1, 1, 3, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1721_valid : lpqSparseCertificateCheck lpqOrder10Cert1721 = true := by
  decide +kernel

theorem lpqOrder10Cert1721_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1721 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1721_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1721.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1721 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1721 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1721 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1721 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1721 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1721 lpqOrder10Cert1721_semantic_valid) s

theorem lpqOrder10Cert1721_real_primal_bound (x : Fin lpqOrder10Cert1721.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1721 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1721 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1721 lpqOrder10Cert1721_valid x h

def lpqOrder10Cert1722 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4520,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 9, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 2, 0, 0, 8, 9, 6, 3, 8, 8, 0, 0, 3, 3, 8, 9, 6, 8, 4, 8, 0, 0, 4, 4, 8, 9, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1722_valid : lpqSparseCertificateCheck lpqOrder10Cert1722 = true := by
  decide +kernel

theorem lpqOrder10Cert1722_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1722 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1722_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1722.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1722 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1722 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1722 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1722 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1722 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1722 lpqOrder10Cert1722_semantic_valid) s

theorem lpqOrder10Cert1722_real_primal_bound (x : Fin lpqOrder10Cert1722.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1722 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1722 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1722 lpqOrder10Cert1722_valid x h

def lpqOrder10Cert1723 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4521,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 1, 6, 1, 6, 9, 9, 9, 1, 1, 0, 1, 6, 6, 2, 9, 9, 9, 2, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 9, 9, 8, 4, 8, 0, 0, 4, 4, 8, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 6, 8, 8, 8, 0, 0, 8, 3, 6, 9, 9, 9, 9, 9, 1, 1, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1723_valid : lpqSparseCertificateCheck lpqOrder10Cert1723 = true := by
  decide +kernel

theorem lpqOrder10Cert1723_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1723 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1723_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1723.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1723 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1723 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1723 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1723 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1723 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1723 lpqOrder10Cert1723_semantic_valid) s

theorem lpqOrder10Cert1723_real_primal_bound (x : Fin lpqOrder10Cert1723.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1723 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1723 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1723 lpqOrder10Cert1723_valid x h

def lpqOrder10Cert1724 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4522,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 9, 9, 9, 1, 1, 0, 1, 6, 6, 2, 9, 9, 9, 2, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 9, 9, 8, 4, 8, 0, 0, 4, 4, 8, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1724_valid : lpqSparseCertificateCheck lpqOrder10Cert1724 = true := by
  decide +kernel

theorem lpqOrder10Cert1724_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1724 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1724_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1724.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1724 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1724 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1724 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1724 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1724 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1724 lpqOrder10Cert1724_semantic_valid) s

theorem lpqOrder10Cert1724_real_primal_bound (x : Fin lpqOrder10Cert1724.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1724 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1724 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1724 lpqOrder10Cert1724_valid x h

def lpqOrder10Cert1725 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4525,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1725_valid : lpqSparseCertificateCheck lpqOrder10Cert1725 = true := by
  decide +kernel

theorem lpqOrder10Cert1725_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1725 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1725_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1725.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1725 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1725 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1725 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1725 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1725 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1725 lpqOrder10Cert1725_semantic_valid) s

theorem lpqOrder10Cert1725_real_primal_bound (x : Fin lpqOrder10Cert1725.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1725 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1725 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1725 lpqOrder10Cert1725_valid x h

def lpqOrder10Cert1726 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4526,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 1, 6, 6, 2, 8, 8, 8, 2, 2, 0, 0, 8, 8, 6, 3, 8, 8, 0, 0, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1726_valid : lpqSparseCertificateCheck lpqOrder10Cert1726 = true := by
  decide +kernel

theorem lpqOrder10Cert1726_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1726 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1726_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1726.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1726 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1726 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1726 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1726 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1726 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1726 lpqOrder10Cert1726_semantic_valid) s

theorem lpqOrder10Cert1726_real_primal_bound (x : Fin lpqOrder10Cert1726.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1726 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1726 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1726 lpqOrder10Cert1726_valid x h

def lpqOrder10Cert1727 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4527,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 0, 6, 6, 2, 9, 9, 9, 2, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1727_valid : lpqSparseCertificateCheck lpqOrder10Cert1727 = true := by
  decide +kernel

theorem lpqOrder10Cert1727_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1727 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1727_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1727.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1727 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1727 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1727 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1727 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1727 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1727 lpqOrder10Cert1727_semantic_valid) s

theorem lpqOrder10Cert1727_real_primal_bound (x : Fin lpqOrder10Cert1727.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1727 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1727 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1727 lpqOrder10Cert1727_valid x h

end Erdos23
