module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3792 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10841,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 1, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 7, 8, 2, 0, 2, 2, 2, 6, 7, 7, 3, 6, 0, 3, 3, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 1, 6, 5, 5, 6, 6, 0, 6, 0, 3, 3, 7, 7, 7, 7, 6, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 5, 9, 9, 9, 9, 1, 3, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3792_valid : lpqSparseCertificateCheck lpqOrder10Cert3792 = true := by
  decide +kernel

theorem lpqOrder10Cert3792_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3792 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3792_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3792.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3792 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3792 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3792 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3792 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3792 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3792 lpqOrder10Cert3792_semantic_valid) s

theorem lpqOrder10Cert3792_real_primal_bound (x : Fin lpqOrder10Cert3792.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3792 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3792 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3792 lpqOrder10Cert3792_valid x h

def lpqOrder10Cert3793 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10842,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 1, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 6, 0, 2, 2, 2, 2, 6, 8, 6, 3, 6, 0, 3, 3, 3, 3, 6, 8, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 1, 1, 6, 5, 6, 6, 6, 0, 6, 0, 2, 2, 7, 5, 7, 7, 7, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 5, 9, 9, 9, 9, 1, 2, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3793_valid : lpqSparseCertificateCheck lpqOrder10Cert3793 = true := by
  decide +kernel

theorem lpqOrder10Cert3793_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3793 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3793_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3793.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3793 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3793 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3793 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3793 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3793 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3793 lpqOrder10Cert3793_semantic_valid) s

theorem lpqOrder10Cert3793_real_primal_bound (x : Fin lpqOrder10Cert3793.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3793 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3793 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3793 lpqOrder10Cert3793_valid x h

def lpqOrder10Cert3794 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10843,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 1, 1, 0, 5, 1, 5, 7, 7, 1, 0, 1, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 7, 7, 3, 6, 0, 3, 3, 3, 3, 6, 7, 7, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 1, 1, 0, 6, 5, 5, 6, 6, 0, 6, 3, 3, 0, 5, 7, 7, 7, 7, 1, 3, 7, 1, 1, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3794_valid : lpqSparseCertificateCheck lpqOrder10Cert3794 = true := by
  decide +kernel

theorem lpqOrder10Cert3794_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3794 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3794_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3794.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3794 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3794 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3794 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3794 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3794 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3794 lpqOrder10Cert3794_semantic_valid) s

theorem lpqOrder10Cert3794_real_primal_bound (x : Fin lpqOrder10Cert3794.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3794 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3794 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3794 lpqOrder10Cert3794_valid x h

def lpqOrder10Cert3795 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10844,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 1, 0, 0, 5, 1, 5, 7, 7, 1, 0, 1, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 7, 7, 3, 6, 0, 3, 3, 3, 3, 6, 7, 7, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 1, 0, 0, 6, 5, 5, 6, 6, 0, 6, 3, 0, 0, 5, 7, 7, 7, 7, 1, 3, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3795_valid : lpqSparseCertificateCheck lpqOrder10Cert3795 = true := by
  decide +kernel

theorem lpqOrder10Cert3795_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3795 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3795_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3795.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3795 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3795 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3795 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3795 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3795 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3795 lpqOrder10Cert3795_semantic_valid) s

theorem lpqOrder10Cert3795_real_primal_bound (x : Fin lpqOrder10Cert3795.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3795 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3795 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3795 lpqOrder10Cert3795_valid x h

def lpqOrder10Cert3796 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10845,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 6, 6, 7, 1, 1, 1, 1, 0, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3796_valid : lpqSparseCertificateCheck lpqOrder10Cert3796 = true := by
  decide +kernel

theorem lpqOrder10Cert3796_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3796 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3796_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3796.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3796 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3796 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3796 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3796 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3796 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3796 lpqOrder10Cert3796_semantic_valid) s

theorem lpqOrder10Cert3796_real_primal_bound (x : Fin lpqOrder10Cert3796.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3796 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3796 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3796 lpqOrder10Cert3796_valid x h

def lpqOrder10Cert3797 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10846,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 8, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3797_valid : lpqSparseCertificateCheck lpqOrder10Cert3797 = true := by
  decide +kernel

theorem lpqOrder10Cert3797_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3797 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3797_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3797.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3797 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3797 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3797 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3797 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3797 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3797 lpqOrder10Cert3797_semantic_valid) s

theorem lpqOrder10Cert3797_real_primal_bound (x : Fin lpqOrder10Cert3797.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3797 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3797 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3797 lpqOrder10Cert3797_valid x h

def lpqOrder10Cert3798 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10847,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 1, 5, 5, 2, 6, 7, 2, 2, 2, 2, 0, 6, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 5, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3798_valid : lpqSparseCertificateCheck lpqOrder10Cert3798 = true := by
  decide +kernel

theorem lpqOrder10Cert3798_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3798 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3798_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3798.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3798 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3798 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3798 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3798 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3798 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3798 lpqOrder10Cert3798_semantic_valid) s

theorem lpqOrder10Cert3798_real_primal_bound (x : Fin lpqOrder10Cert3798.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3798 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3798 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3798 lpqOrder10Cert3798_valid x h

def lpqOrder10Cert3799 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10848,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 0, 5, 5, 2, 6, 7, 2, 2, 2, 2, 0, 6, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 5, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3799_valid : lpqSparseCertificateCheck lpqOrder10Cert3799 = true := by
  decide +kernel

theorem lpqOrder10Cert3799_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3799 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3799_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3799.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3799 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3799 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3799 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3799 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3799 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3799 lpqOrder10Cert3799_semantic_valid) s

theorem lpqOrder10Cert3799_real_primal_bound (x : Fin lpqOrder10Cert3799.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3799 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3799 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3799 lpqOrder10Cert3799_valid x h

def lpqOrder10Cert3800 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10849,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 6, 0, 2, 2, 2, 2, 6, 8, 6, 3, 6, 0, 3, 3, 3, 3, 6, 8, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 0, 0, 6, 5, 6, 6, 6, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3800_valid : lpqSparseCertificateCheck lpqOrder10Cert3800 = true := by
  decide +kernel

theorem lpqOrder10Cert3800_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3800 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3800_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3800.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3800 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3800 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3800 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3800 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3800 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3800 lpqOrder10Cert3800_semantic_valid) s

theorem lpqOrder10Cert3800_real_primal_bound (x : Fin lpqOrder10Cert3800.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3800 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3800 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3800 lpqOrder10Cert3800_valid x h

def lpqOrder10Cert3801 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10850,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 6, 6, 1, 1, 1, 1, 0, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 6, 8, 3, 6, 0, 3, 3, 3, 3, 6, 6, 8, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 6, 5, 6, 6, 0, 6, 0, 0, 0, 7, 7, 5, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3801_valid : lpqSparseCertificateCheck lpqOrder10Cert3801 = true := by
  decide +kernel

theorem lpqOrder10Cert3801_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3801 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3801_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3801.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3801 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3801 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3801 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3801 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3801 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3801 lpqOrder10Cert3801_semantic_valid) s

theorem lpqOrder10Cert3801_real_primal_bound (x : Fin lpqOrder10Cert3801.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3801 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3801 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3801 lpqOrder10Cert3801_valid x h

def lpqOrder10Cert3802 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10851,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 6, 6, 1, 1, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 6, 8, 3, 6, 0, 3, 3, 3, 3, 6, 6, 8, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 6, 5, 6, 6, 0, 6, 0, 0, 0, 7, 7, 5, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3802_valid : lpqSparseCertificateCheck lpqOrder10Cert3802 = true := by
  decide +kernel

theorem lpqOrder10Cert3802_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3802 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3802_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3802.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3802 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3802 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3802 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3802 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3802 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3802 lpqOrder10Cert3802_semantic_valid) s

theorem lpqOrder10Cert3802_real_primal_bound (x : Fin lpqOrder10Cert3802.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3802 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3802 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3802 lpqOrder10Cert3802_valid x h

def lpqOrder10Cert3803 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10852,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 6, 6, 1, 1, 1, 1, 0, 5, 5, 2, 7, 8, 2, 0, 2, 2, 2, 6, 6, 7, 3, 6, 0, 3, 3, 3, 3, 6, 6, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 6, 5, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 6, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3803_valid : lpqSparseCertificateCheck lpqOrder10Cert3803 = true := by
  decide +kernel

theorem lpqOrder10Cert3803_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3803 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3803_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3803.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3803 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3803 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3803 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3803 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3803 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3803 lpqOrder10Cert3803_semantic_valid) s

theorem lpqOrder10Cert3803_real_primal_bound (x : Fin lpqOrder10Cert3803.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3803 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3803 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3803 lpqOrder10Cert3803_valid x h

def lpqOrder10Cert3804 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10853,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 3, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 6, 6, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 6, 0, 3, 3, 3, 3, 6, 6, 7, 6, 4, 0, 4, 4, 4, 0, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 6, 5, 6, 6, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 9, 6, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3804_valid : lpqSparseCertificateCheck lpqOrder10Cert3804 = true := by
  decide +kernel

theorem lpqOrder10Cert3804_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3804 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3804_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3804.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3804 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3804 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3804 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3804 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3804 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3804 lpqOrder10Cert3804_semantic_valid) s

theorem lpqOrder10Cert3804_real_primal_bound (x : Fin lpqOrder10Cert3804.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3804 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3804 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3804 lpqOrder10Cert3804_valid x h

def lpqOrder10Cert3805 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10854,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 6, 6, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 0, 6, 6, 7, 3, 6, 0, 3, 3, 3, 3, 6, 6, 7, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 6, 5, 6, 6, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 5, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3805_valid : lpqSparseCertificateCheck lpqOrder10Cert3805 = true := by
  decide +kernel

theorem lpqOrder10Cert3805_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3805 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3805_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3805.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3805 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3805 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3805 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3805 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3805 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3805 lpqOrder10Cert3805_semantic_valid) s

theorem lpqOrder10Cert3805_real_primal_bound (x : Fin lpqOrder10Cert3805.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3805 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3805 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3805 lpqOrder10Cert3805_valid x h

def lpqOrder10Cert3806 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10855,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 6, 6, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 6, 0, 3, 3, 3, 3, 6, 6, 7, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 6, 5, 6, 6, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3806_valid : lpqSparseCertificateCheck lpqOrder10Cert3806 = true := by
  decide +kernel

theorem lpqOrder10Cert3806_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3806 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3806_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3806.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3806 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3806 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3806 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3806 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3806 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3806 lpqOrder10Cert3806_semantic_valid) s

theorem lpqOrder10Cert3806_real_primal_bound (x : Fin lpqOrder10Cert3806.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3806 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3806 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3806 lpqOrder10Cert3806_valid x h

def lpqOrder10Cert3807 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10856,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 0, 0, 0, 0, 0, 6, 1, 6, 6, 6, 0, 1, 1, 1, 1, 6, 6, 2, 6, 6, 0, 2, 2, 2, 2, 6, 6, 6, 3, 6, 0, 3, 3, 3, 3, 6, 6, 6, 6, 4, 0, 4, 4, 4, 4, 5, 6, 6, 6, 6, 5, 0, 0, 0, 0, 6, 6, 6, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3807_valid : lpqSparseCertificateCheck lpqOrder10Cert3807 = true := by
  decide +kernel

theorem lpqOrder10Cert3807_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3807 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3807_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3807.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3807 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3807 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3807 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3807 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3807 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3807 lpqOrder10Cert3807_semantic_valid) s

theorem lpqOrder10Cert3807_real_primal_bound (x : Fin lpqOrder10Cert3807.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3807 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3807 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3807 lpqOrder10Cert3807_valid x h

def lpqOrder10Cert3808 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10857,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 6, 0, 2, 2, 2, 2, 6, 7, 6, 3, 6, 0, 3, 3, 3, 3, 6, 7, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 0, 0, 6, 5, 6, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3808_valid : lpqSparseCertificateCheck lpqOrder10Cert3808 = true := by
  decide +kernel

theorem lpqOrder10Cert3808_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3808 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3808_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3808.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3808 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3808 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3808 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3808 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3808 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3808 lpqOrder10Cert3808_semantic_valid) s

theorem lpqOrder10Cert3808_real_primal_bound (x : Fin lpqOrder10Cert3808.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3808 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3808 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3808 lpqOrder10Cert3808_valid x h

def lpqOrder10Cert3809 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10858,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 0, 0, 5, 1, 6, 6, 6, 1, 1, 1, 1, 1, 6, 6, 2, 6, 6, 0, 2, 2, 2, 2, 6, 6, 6, 3, 6, 0, 3, 3, 3, 3, 6, 6, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 0, 0, 6, 6, 6, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3809_valid : lpqSparseCertificateCheck lpqOrder10Cert3809 = true := by
  decide +kernel

theorem lpqOrder10Cert3809_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3809 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3809_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3809.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3809 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3809 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3809 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3809 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3809 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3809 lpqOrder10Cert3809_semantic_valid) s

theorem lpqOrder10Cert3809_real_primal_bound (x : Fin lpqOrder10Cert3809.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3809 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3809 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3809 lpqOrder10Cert3809_valid x h

def lpqOrder10Cert3810 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10859,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 7, 7, 1, 0, 1, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 7, 7, 3, 6, 0, 3, 3, 3, 3, 6, 7, 7, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 5, 5, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3810_valid : lpqSparseCertificateCheck lpqOrder10Cert3810 = true := by
  decide +kernel

theorem lpqOrder10Cert3810_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3810 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3810_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3810.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3810 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3810 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3810 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3810 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3810 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3810 lpqOrder10Cert3810_semantic_valid) s

theorem lpqOrder10Cert3810_real_primal_bound (x : Fin lpqOrder10Cert3810.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3810 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3810 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3810 lpqOrder10Cert3810_valid x h

def lpqOrder10Cert3811 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10860,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 6, 6, 1, 1, 1, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 6, 0, 3, 3, 3, 3, 6, 6, 7, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 6, 5, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3811_valid : lpqSparseCertificateCheck lpqOrder10Cert3811 = true := by
  decide +kernel

theorem lpqOrder10Cert3811_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3811 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3811_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3811.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3811 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3811 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3811 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3811 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3811 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3811 lpqOrder10Cert3811_semantic_valid) s

theorem lpqOrder10Cert3811_real_primal_bound (x : Fin lpqOrder10Cert3811.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3811 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3811 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3811 lpqOrder10Cert3811_valid x h

def lpqOrder10Cert3812 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10861,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 6, 6, 1, 1, 1, 1, 1, 5, 5, 2, 6, 6, 2, 2, 2, 2, 2, 6, 6, 6, 3, 6, 0, 3, 3, 3, 3, 6, 6, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 6, 6, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3812_valid : lpqSparseCertificateCheck lpqOrder10Cert3812 = true := by
  decide +kernel

theorem lpqOrder10Cert3812_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3812 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3812_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3812.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3812 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3812 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3812 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3812 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3812 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3812 lpqOrder10Cert3812_semantic_valid) s

theorem lpqOrder10Cert3812_real_primal_bound (x : Fin lpqOrder10Cert3812.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3812 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3812 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3812 lpqOrder10Cert3812_valid x h

def lpqOrder10Cert3813 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10862,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 6, 6, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 6, 0, 3, 3, 3, 3, 6, 6, 7, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 6, 5, 6, 6, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3813_valid : lpqSparseCertificateCheck lpqOrder10Cert3813 = true := by
  decide +kernel

theorem lpqOrder10Cert3813_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3813 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3813_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3813.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3813 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3813 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3813 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3813 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3813 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3813 lpqOrder10Cert3813_semantic_valid) s

theorem lpqOrder10Cert3813_real_primal_bound (x : Fin lpqOrder10Cert3813.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3813 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3813 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3813 lpqOrder10Cert3813_valid x h

def lpqOrder10Cert3814 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10863,
  edges := [(0, 4), (0, 5), (0, 6), (0, 8), (1, 4), (1, 5), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 2, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 4, 4, 5, 0, 0, 0, 1, 0, 4, 4, 1, 4, 5, 1, 1, 0, 1, 1, 4, 4, 4, 2, 6, 2, 0, 2, 2, 2, 4, 5, 5, 6, 3, 0, 3, 3, 3, 3, 5, 4, 4, 4, 5, 4, 0, 0, 1, 0, 4, 5, 5, 4, 5, 0, 5, 0, 1, 0, 5, 6, 4, 6, 6, 0, 0, 6, 2, 0, 6, 4, 7, 7, 7, 1, 1, 2, 7, 1, 7, 8, 8, 8, 8, 0, 0, 0, 1, 8, 4, 4, 4, 4, 5, 9, 9, 9, 9, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3814_valid : lpqSparseCertificateCheck lpqOrder10Cert3814 = true := by
  decide +kernel

theorem lpqOrder10Cert3814_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3814 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3814_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3814.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3814 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3814 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3814 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3814 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3814 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3814 lpqOrder10Cert3814_semantic_valid) s

theorem lpqOrder10Cert3814_real_primal_bound (x : Fin lpqOrder10Cert3814.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3814 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3814 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3814 lpqOrder10Cert3814_valid x h

def lpqOrder10Cert3815 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10864,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (2, 9), (3, 5), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 5, 6, 0, 0, 0, 0, 0, 5, 1, 5, 5, 6, 1, 1, 1, 1, 0, 5, 5, 2, 5, 6, 2, 2, 0, 2, 2, 5, 5, 5, 3, 7, 3, 0, 3, 3, 3, 6, 6, 6, 7, 4, 0, 4, 4, 4, 4, 5, 5, 5, 5, 6, 5, 0, 0, 0, 0, 6, 6, 6, 5, 6, 0, 6, 0, 0, 0, 7, 7, 5, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3815_valid : lpqSparseCertificateCheck lpqOrder10Cert3815 = true := by
  decide +kernel

theorem lpqOrder10Cert3815_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3815 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3815_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3815.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3815 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3815 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3815 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3815 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3815 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3815 lpqOrder10Cert3815_semantic_valid) s

theorem lpqOrder10Cert3815_real_primal_bound (x : Fin lpqOrder10Cert3815.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3815 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3815 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3815 lpqOrder10Cert3815_valid x h

def lpqOrder10Cert3816 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10865,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (2, 9), (3, 5), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 5, 6, 0, 0, 0, 0, 0, 5, 1, 5, 5, 6, 1, 1, 1, 1, 1, 5, 5, 2, 5, 6, 2, 2, 0, 2, 2, 5, 5, 5, 3, 7, 3, 0, 3, 3, 3, 6, 6, 6, 7, 4, 0, 4, 4, 4, 4, 5, 5, 5, 5, 6, 5, 0, 0, 0, 0, 6, 6, 6, 5, 6, 0, 6, 0, 0, 0, 7, 7, 5, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3816_valid : lpqSparseCertificateCheck lpqOrder10Cert3816 = true := by
  decide +kernel

theorem lpqOrder10Cert3816_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3816 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3816_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3816.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3816 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3816 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3816 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3816 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3816 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3816 lpqOrder10Cert3816_semantic_valid) s

theorem lpqOrder10Cert3816_real_primal_bound (x : Fin lpqOrder10Cert3816.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3816 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3816 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3816 lpqOrder10Cert3816_valid x h

def lpqOrder10Cert3817 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10866,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 5, 6, 0, 0, 0, 0, 0, 5, 1, 5, 5, 6, 1, 1, 1, 1, 1, 5, 5, 2, 5, 6, 2, 2, 2, 2, 2, 5, 5, 5, 3, 7, 3, 0, 3, 3, 3, 6, 6, 6, 7, 4, 0, 4, 4, 4, 4, 5, 5, 5, 5, 6, 5, 0, 0, 0, 0, 6, 6, 6, 5, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3817_valid : lpqSparseCertificateCheck lpqOrder10Cert3817 = true := by
  decide +kernel

theorem lpqOrder10Cert3817_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3817 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3817_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3817.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3817 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3817 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3817 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3817 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3817 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3817 lpqOrder10Cert3817_semantic_valid) s

theorem lpqOrder10Cert3817_real_primal_bound (x : Fin lpqOrder10Cert3817.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3817 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3817 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3817 lpqOrder10Cert3817_valid x h

def lpqOrder10Cert3818 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10867,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 5, 6, 0, 0, 0, 0, 0, 5, 1, 5, 5, 6, 1, 1, 1, 1, 1, 5, 5, 2, 5, 6, 2, 2, 2, 2, 2, 5, 5, 5, 3, 6, 3, 3, 3, 3, 3, 6, 6, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 5, 5, 6, 5, 0, 0, 0, 0, 6, 6, 6, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3818_valid : lpqSparseCertificateCheck lpqOrder10Cert3818 = true := by
  decide +kernel

theorem lpqOrder10Cert3818_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3818 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3818_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3818.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3818 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3818 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3818 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3818 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3818 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3818 lpqOrder10Cert3818_semantic_valid) s

theorem lpqOrder10Cert3818_real_primal_bound (x : Fin lpqOrder10Cert3818.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3818 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3818 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3818 lpqOrder10Cert3818_valid x h

def lpqOrder10Cert3819 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10868,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 5), (3, 6), (3, 7), (3, 8), (3, 9), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 5, 5, 0, 0, 0, 0, 0, 5, 1, 5, 5, 5, 1, 1, 1, 1, 1, 5, 5, 2, 5, 5, 2, 2, 2, 2, 2, 5, 5, 5, 3, 5, 3, 3, 3, 3, 3, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 0, 0, 0, 0, 6, 6, 6, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3819_valid : lpqSparseCertificateCheck lpqOrder10Cert3819 = true := by
  decide +kernel

theorem lpqOrder10Cert3819_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3819 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3819_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3819.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3819 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3819 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3819 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3819 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3819 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3819 lpqOrder10Cert3819_semantic_valid) s

theorem lpqOrder10Cert3819_real_primal_bound (x : Fin lpqOrder10Cert3819.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3819 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3819 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3819 lpqOrder10Cert3819_valid x h

def lpqOrder10Cert3820 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10869,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3820_valid : lpqSparseCertificateCheck lpqOrder10Cert3820 = true := by
  decide +kernel

theorem lpqOrder10Cert3820_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3820 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3820_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3820.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3820 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3820 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3820 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3820 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3820 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3820 lpqOrder10Cert3820_semantic_valid) s

theorem lpqOrder10Cert3820_real_primal_bound (x : Fin lpqOrder10Cert3820.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3820 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3820 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3820 lpqOrder10Cert3820_valid x h

def lpqOrder10Cert3821 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10872,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 0, 0, 0, 1, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 8, 0, 0, 3, 3, 0, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 9, 5, 0, 0, 1, 0, 6, 6, 6, 7, 9, 0, 6, 0, 1, 0, 7, 7, 6, 7, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 6, 7, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3821_valid : lpqSparseCertificateCheck lpqOrder10Cert3821 = true := by
  decide +kernel

theorem lpqOrder10Cert3821_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3821 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3821_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3821.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3821 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3821 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3821 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3821 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3821 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3821 lpqOrder10Cert3821_semantic_valid) s

theorem lpqOrder10Cert3821_real_primal_bound (x : Fin lpqOrder10Cert3821.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3821 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3821 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3821 lpqOrder10Cert3821_valid x h

def lpqOrder10Cert3822 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10874,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3822_valid : lpqSparseCertificateCheck lpqOrder10Cert3822 = true := by
  decide +kernel

theorem lpqOrder10Cert3822_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3822 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3822_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3822.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3822 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3822 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3822 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3822 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3822 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3822 lpqOrder10Cert3822_semantic_valid) s

theorem lpqOrder10Cert3822_real_primal_bound (x : Fin lpqOrder10Cert3822.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3822 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3822 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3822 lpqOrder10Cert3822_valid x h

def lpqOrder10Cert3823 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10898,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 8, 0, 0, 1, 1, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 9, 7, 7, 3, 8, 1, 2, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 3, 5, 5, 6, 9, 8, 5, 0, 1, 1, 0, 6, 5, 6, 9, 8, 0, 6, 2, 2, 0, 5, 7, 7, 7, 8, 1, 2, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 8, 0, 0, 3, 3, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3823_valid : lpqSparseCertificateCheck lpqOrder10Cert3823 = true := by
  decide +kernel

theorem lpqOrder10Cert3823_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3823 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3823_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3823.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3823 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3823 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3823 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3823 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3823 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3823 lpqOrder10Cert3823_semantic_valid) s

theorem lpqOrder10Cert3823_real_primal_bound (x : Fin lpqOrder10Cert3823.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3823 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3823 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3823 lpqOrder10Cert3823_valid x h

def lpqOrder10Cert3824 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10901,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 0, 0, 6, 1, 6, 7, 9, 0, 1, 1, 0, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 8, 0, 0, 3, 3, 0, 8, 9, 8, 8, 4, 0, 0, 0, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 6, 7, 8, 0, 0, 7, 0, 0, 8, 6, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3824_valid : lpqSparseCertificateCheck lpqOrder10Cert3824 = true := by
  decide +kernel

theorem lpqOrder10Cert3824_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3824 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3824_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3824.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3824 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3824 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3824 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3824 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3824 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3824 lpqOrder10Cert3824_semantic_valid) s

theorem lpqOrder10Cert3824_real_primal_bound (x : Fin lpqOrder10Cert3824.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3824 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3824 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3824 lpqOrder10Cert3824_valid x h

def lpqOrder10Cert3825 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10902,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 7, 0, 0, 1, 1, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 0, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 9, 7, 7, 3, 7, 1, 2, 3, 3, 3, 5, 7, 7, 7, 4, 1, 2, 4, 4, 3, 5, 5, 6, 9, 7, 5, 0, 1, 1, 0, 6, 5, 6, 9, 7, 0, 6, 2, 2, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 3, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 7, 0, 0, 3, 3, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3825_valid : lpqSparseCertificateCheck lpqOrder10Cert3825 = true := by
  decide +kernel

theorem lpqOrder10Cert3825_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3825 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3825_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3825.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3825 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3825 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3825 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3825 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3825 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3825 lpqOrder10Cert3825_semantic_valid) s

theorem lpqOrder10Cert3825_real_primal_bound (x : Fin lpqOrder10Cert3825.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3825 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3825 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3825 lpqOrder10Cert3825_valid x h

def lpqOrder10Cert3826 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10903,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 0, 6, 7, 2, 7, 7, 0, 2, 2, 2, 0, 8, 7, 7, 3, 7, 1, 2, 3, 3, 3, 8, 7, 7, 7, 4, 1, 2, 4, 4, 3, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 3, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 8, 0, 0, 3, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3826_valid : lpqSparseCertificateCheck lpqOrder10Cert3826 = true := by
  decide +kernel

theorem lpqOrder10Cert3826_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3826 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3826_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3826.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3826 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3826 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3826 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3826 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3826 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3826 lpqOrder10Cert3826_semantic_valid) s

theorem lpqOrder10Cert3826_real_primal_bound (x : Fin lpqOrder10Cert3826.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3826 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3826 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3826 lpqOrder10Cert3826_valid x h

def lpqOrder10Cert3827 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10905,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 4, 6, 2, 0, 4, 4, 5, 1, 3, 3, 2, 4, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 0, 0, 8, 6, 2, 7, 8, 9, 0, 2, 2, 2, 8, 6, 7, 3, 8, 9, 0, 3, 2, 2, 8, 6, 8, 7, 4, 9, 0, 2, 4, 0, 9, 6, 9, 7, 8, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 6, 7, 7, 8, 9, 0, 7, 2, 2, 8, 6, 8, 7, 8, 9, 0, 2, 8, 0, 9, 6, 9, 7, 8, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((24 : ℚ) / (1 : ℚ))), (8, ((1 : ℚ) / (2 : ℚ))), (16, ((1 : ℚ) / (2 : ℚ))), (68, ((24 : ℚ) / (1 : ℚ))), (206, ((1 : ℚ) / (2 : ℚ))), (342, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [(7, ((23 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3827_valid : lpqSparseCertificateCheck lpqOrder10Cert3827 = true := by
  decide +kernel

theorem lpqOrder10Cert3827_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3827 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3827_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3827.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3827 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3827 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3827 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3827 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3827 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3827 lpqOrder10Cert3827_semantic_valid) s

theorem lpqOrder10Cert3827_real_primal_bound (x : Fin lpqOrder10Cert3827.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3827 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3827 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3827 lpqOrder10Cert3827_valid x h

def lpqOrder10Cert3828 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10906,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (3, 7), (4, 9), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 1, 1, 1, 1, 1, 0, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 3, 1, 2, 2, 1, 2, 3, 0, 2, 2, 2, 4, 1, 1, 2, 1, 3, 2, 0, 4, 4, 4, 1, 3, 2, 3, 3, 2, 4, 0, 4, 4, 3, 1, 2, 3, 3, 2, 4, 4, 0, 4, 3, 3, 2, 1, 1, 4, 4, 4, 4, 0, 3, 3, 2, 3, 2, 1, 1, 3, 3, 3, 0, 2, 1, 2, 2, 1, 3, 1, 3, 3, 2, 0, 1, 2, 1, 2, 2, 2, 2, 2, 1, 1, 0, 1, 2, 1, 3, 3, 1, 3, 2, 2, 1, 0],
  parents := [0, 6, 6, 7, 9, 0, 8, 8, 0, 8, 8, 1, 6, 7, 9, 0, 1, 1, 6, 1, 8, 6, 2, 7, 9, 0, 2, 1, 6, 1, 8, 7, 6, 3, 9, 0, 1, 3, 7, 1, 8, 9, 6, 7, 4, 0, 1, 1, 9, 4, 5, 6, 6, 7, 9, 5, 8, 8, 0, 8, 8, 6, 6, 7, 9, 0, 6, 1, 6, 1, 8, 7, 6, 7, 9, 0, 1, 7, 7, 1, 8, 6, 6, 7, 9, 0, 8, 8, 8, 8, 8, 9, 6, 7, 9, 0, 1, 1, 9, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (4 : ℚ))), (4, ((25 : ℚ) / (4 : ℚ))), (8, ((25 : ℚ) / (4 : ℚ))), (16, ((25 : ℚ) / (4 : ℚ))), (18, ((25 : ℚ) / (4 : ℚ))), (20, ((25 : ℚ) / (4 : ℚ))), (24, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3828_valid : lpqSparseCertificateCheck lpqOrder10Cert3828 = true := by
  decide +kernel

theorem lpqOrder10Cert3828_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3828 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3828_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3828.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3828 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3828 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3828 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3828 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3828 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3828 lpqOrder10Cert3828_semantic_valid) s

theorem lpqOrder10Cert3828_real_primal_bound (x : Fin lpqOrder10Cert3828.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3828 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3828 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3828 lpqOrder10Cert3828_valid x h

def lpqOrder10Cert3829 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10909,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 6, 1, 3, 3, 1, 5, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 6, 2, 4, 4, 0, 7, 3, 3, 5, 1, 1, 5, 3, 3, 7, 0, 4, 4, 2, 6, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 5, 2, 2, 2, 0, 4, 5, 1, 3, 3, 1, 6, 2, 2, 4, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 1, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 1, 8, 7, 8, 3, 9, 0, 1, 3, 3, 1, 8, 9, 6, 7, 4, 0, 1, 1, 2, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 1, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 6, 8, 8, 9, 0, 2, 3, 8, 1, 8, 9, 6, 7, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (0, 4), (2, 4), (3, 4), (5, 6), (5, 7), (5, 9), (8, 9)],
  weights := [25, 49, 25, 25, 25, 25, 49, 25],
  dualCuts := [(264, ((24 : ℚ) / (1 : ℚ))), (361, ((1 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3829_valid : lpqSparseCertificateCheck lpqOrder10Cert3829 = true := by
  decide +kernel

theorem lpqOrder10Cert3829_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3829 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3829_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3829.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3829 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3829 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3829 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3829 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3829 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3829 lpqOrder10Cert3829_semantic_valid) s

theorem lpqOrder10Cert3829_real_primal_bound (x : Fin lpqOrder10Cert3829.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3829 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3829 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3829 lpqOrder10Cert3829_valid x h

def lpqOrder10Cert3830 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10912,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 2, 3, 0, 4, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 8, 7, 8, 3, 8, 0, 1, 3, 3, 1, 8, 9, 8, 8, 4, 0, 2, 3, 4, 4, 5, 6, 8, 8, 8, 5, 2, 3, 0, 4, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 6, 8, 8, 8, 0, 2, 3, 8, 4, 8, 9, 6, 7, 9, 0, 1, 1, 4, 9],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3830_valid : lpqSparseCertificateCheck lpqOrder10Cert3830 = true := by
  decide +kernel

theorem lpqOrder10Cert3830_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3830 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3830_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3830.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3830 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3830 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3830 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3830 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3830 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3830 lpqOrder10Cert3830_semantic_valid) s

theorem lpqOrder10Cert3830_real_primal_bound (x : Fin lpqOrder10Cert3830.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3830 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3830 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3830 lpqOrder10Cert3830_valid x h

def lpqOrder10Cert3831 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10913,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 2, 4, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 1, 8, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 1, 8, 7, 8, 3, 9, 0, 1, 3, 3, 1, 8, 9, 6, 7, 4, 0, 1, 1, 1, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 1, 8, 6, 6, 7, 9, 0, 6, 1, 1, 1, 8, 7, 6, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 1, 8, 9, 6, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (2, 4), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3831_valid : lpqSparseCertificateCheck lpqOrder10Cert3831 = true := by
  decide +kernel

theorem lpqOrder10Cert3831_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3831 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3831_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3831.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3831 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3831 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3831 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3831 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3831 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3831 lpqOrder10Cert3831_semantic_valid) s

theorem lpqOrder10Cert3831_real_primal_bound (x : Fin lpqOrder10Cert3831.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3831 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3831 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3831 lpqOrder10Cert3831_valid x h

def lpqOrder10Cert3832 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10915,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 8, 7, 8, 3, 8, 0, 1, 3, 3, 1, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 1, 8, 9, 6, 7, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3832_valid : lpqSparseCertificateCheck lpqOrder10Cert3832 = true := by
  decide +kernel

theorem lpqOrder10Cert3832_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3832 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3832_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3832.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3832 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3832 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3832 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3832 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3832 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3832 lpqOrder10Cert3832_semantic_valid) s

theorem lpqOrder10Cert3832_real_primal_bound (x : Fin lpqOrder10Cert3832.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3832 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3832 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3832 lpqOrder10Cert3832_valid x h

def lpqOrder10Cert3833 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10916,
  edges := [(0, 4), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 2, 3, 3, 3, 0, 4, 4, 4, 2, 2, 1, 1, 3, 3, 4, 0, 4, 4, 2, 2, 3, 3, 1, 3, 4, 4, 0, 4, 2, 2, 3, 3, 3, 1, 4, 4, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 2, 2, 2, 1, 3, 3, 3, 1, 1, 0],
  parents := [0, 7, 7, 9, 0, 1, 2, 0, 0, 7, 7, 1, 7, 9, 0, 1, 2, 1, 1, 7, 7, 7, 2, 9, 0, 1, 2, 2, 2, 7, 7, 7, 7, 3, 0, 1, 2, 9, 9, 3, 4, 7, 7, 9, 4, 1, 2, 0, 0, 7, 7, 5, 7, 9, 0, 5, 2, 1, 1, 7, 7, 7, 6, 9, 0, 1, 6, 2, 2, 7, 7, 7, 7, 9, 0, 1, 2, 7, 0, 7, 8, 8, 8, 9, 0, 1, 2, 0, 8, 8, 7, 7, 7, 9, 0, 1, 2, 9, 9, 9],
  demands := [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3833_valid : lpqSparseCertificateCheck lpqOrder10Cert3833 = true := by
  decide +kernel

theorem lpqOrder10Cert3833_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3833 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3833_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3833.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3833 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3833 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3833 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3833 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3833 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3833 lpqOrder10Cert3833_semantic_valid) s

theorem lpqOrder10Cert3833_real_primal_bound (x : Fin lpqOrder10Cert3833.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3833 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3833 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3833 lpqOrder10Cert3833_valid x h

def lpqOrder10Cert3834 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10920,
  edges := [(0, 4), (0, 7), (1, 5), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 0, 8, 8, 0, 4, 7, 7, 1, 7, 8, 8, 1, 8, 1, 5, 7, 7, 7, 2, 8, 8, 8, 2, 2, 6, 7, 4, 5, 6, 3, 8, 8, 8, 9, 3, 3, 4, 7, 7, 8, 4, 8, 8, 0, 4, 7, 7, 5, 7, 8, 8, 5, 8, 1, 5, 7, 7, 7, 6, 8, 8, 8, 6, 2, 6, 7, 7, 7, 7, 9, 0, 1, 2, 7, 4, 7, 4, 5, 6, 8, 8, 8, 8, 9, 8, 3, 7, 7, 7, 9, 8, 8, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3834_valid : lpqSparseCertificateCheck lpqOrder10Cert3834 = true := by
  decide +kernel

theorem lpqOrder10Cert3834_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3834 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3834_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3834.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3834 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3834 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3834 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3834 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3834 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3834 lpqOrder10Cert3834_semantic_valid) s

theorem lpqOrder10Cert3834_real_primal_bound (x : Fin lpqOrder10Cert3834.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3834 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3834 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3834 lpqOrder10Cert3834_valid x h

def lpqOrder10Cert3835 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10921,
  edges := [(0, 4), (0, 7), (1, 5), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0],
  parents := [0, 7, 7, 8, 0, 8, 8, 0, 4, 7, 7, 1, 7, 8, 8, 1, 8, 1, 5, 7, 7, 7, 2, 8, 8, 8, 2, 2, 6, 7, 4, 5, 6, 3, 8, 8, 8, 8, 3, 3, 4, 7, 7, 8, 4, 8, 8, 0, 4, 7, 7, 5, 7, 8, 8, 5, 8, 1, 5, 7, 7, 7, 6, 8, 8, 8, 6, 2, 6, 7, 7, 7, 7, 8, 0, 1, 2, 7, 7, 7, 4, 5, 6, 8, 8, 8, 8, 8, 8, 3, 7, 7, 7, 9, 8, 8, 8, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3835_valid : lpqSparseCertificateCheck lpqOrder10Cert3835 = true := by
  decide +kernel

theorem lpqOrder10Cert3835_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3835 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3835_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3835.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3835 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3835 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3835 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3835 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3835 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3835 lpqOrder10Cert3835_semantic_valid) s

theorem lpqOrder10Cert3835_real_primal_bound (x : Fin lpqOrder10Cert3835.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3835 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3835 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3835 lpqOrder10Cert3835_valid x h

def lpqOrder10Cert3836 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10922,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 6, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (20, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3836_valid : lpqSparseCertificateCheck lpqOrder10Cert3836 = true := by
  decide +kernel

theorem lpqOrder10Cert3836_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3836 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3836_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3836.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3836 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3836 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3836 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3836 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3836 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3836 lpqOrder10Cert3836_semantic_valid) s

theorem lpqOrder10Cert3836_real_primal_bound (x : Fin lpqOrder10Cert3836.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3836 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3836 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3836 lpqOrder10Cert3836_valid x h

def lpqOrder10Cert3837 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10932,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 8, 0, 2, 3, 0, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 1, 8, 7, 8, 3, 8, 0, 1, 3, 3, 1, 8, 9, 8, 8, 4, 0, 2, 3, 4, 4, 5, 9, 8, 8, 8, 5, 2, 3, 0, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 9, 8, 8, 8, 0, 2, 3, 8, 0, 9, 9, 8, 8, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3837_valid : lpqSparseCertificateCheck lpqOrder10Cert3837 = true := by
  decide +kernel

theorem lpqOrder10Cert3837_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3837 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3837_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3837.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3837 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3837 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3837 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3837 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3837 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3837 lpqOrder10Cert3837_semantic_valid) s

theorem lpqOrder10Cert3837_real_primal_bound (x : Fin lpqOrder10Cert3837.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3837 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3837 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3837 lpqOrder10Cert3837_valid x h

def lpqOrder10Cert3838 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10934,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 1, 8, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 1, 8, 9, 9, 7, 4, 0, 1, 1, 1, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 1, 8, 6, 6, 7, 9, 0, 6, 1, 1, 1, 8, 7, 6, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 1, 8, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3838_valid : lpqSparseCertificateCheck lpqOrder10Cert3838 = true := by
  decide +kernel

theorem lpqOrder10Cert3838_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3838 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3838_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3838.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3838 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3838 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3838 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3838 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3838 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3838 lpqOrder10Cert3838_semantic_valid) s

theorem lpqOrder10Cert3838_real_primal_bound (x : Fin lpqOrder10Cert3838.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3838 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3838 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3838 lpqOrder10Cert3838_valid x h

def lpqOrder10Cert3839 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10935,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 4, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 1, 8, 7, 8, 3, 9, 0, 1, 3, 3, 1, 9, 9, 8, 8, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 1, 1, 8, 7, 6, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 8, 8, 9, 0, 1, 1, 0, 9],
  demands := [(2, 4), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3839_valid : lpqSparseCertificateCheck lpqOrder10Cert3839 = true := by
  decide +kernel

theorem lpqOrder10Cert3839_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3839 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3839_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3839.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3839 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3839 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3839 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3839 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3839 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3839 lpqOrder10Cert3839_semantic_valid) s

theorem lpqOrder10Cert3839_real_primal_bound (x : Fin lpqOrder10Cert3839.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3839 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3839 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3839 lpqOrder10Cert3839_valid x h

end Erdos23
