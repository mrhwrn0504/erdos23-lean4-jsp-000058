module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3696 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10623,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 1, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 9, 9, 0, 0, 0, 0, 6, 1, 6, 6, 9, 9, 1, 1, 1, 1, 6, 6, 2, 6, 9, 9, 2, 2, 2, 0, 6, 6, 6, 3, 9, 9, 3, 3, 3, 0, 9, 9, 6, 6, 4, 9, 0, 0, 0, 4, 9, 9, 6, 6, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 9, 9, 6, 0, 0, 0, 7, 7, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3696_valid : lpqSparseCertificateCheck lpqOrder10Cert3696 = true := by
  decide +kernel

theorem lpqOrder10Cert3696_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3696 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3696_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3696.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3696 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3696 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3696 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3696 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3696 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3696 lpqOrder10Cert3696_semantic_valid) s

theorem lpqOrder10Cert3696_real_primal_bound (x : Fin lpqOrder10Cert3696.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3696 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3696 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3696 lpqOrder10Cert3696_valid x h

def lpqOrder10Cert3697 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10624,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 1, 0, 1, 0, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 7, 7, 7, 5, 0, 0, 1, 0, 6, 6, 7, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3697_valid : lpqSparseCertificateCheck lpqOrder10Cert3697 = true := by
  decide +kernel

theorem lpqOrder10Cert3697_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3697 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3697_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3697.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3697 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3697 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3697 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3697 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3697 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3697 lpqOrder10Cert3697_semantic_valid) s

theorem lpqOrder10Cert3697_real_primal_bound (x : Fin lpqOrder10Cert3697.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3697 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3697 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3697 lpqOrder10Cert3697_valid x h

def lpqOrder10Cert3698 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10625,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 5, 1, 1, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 6, 0, 1, 1, 0, 1, 8, 1, 6, 6, 6, 0, 1, 1, 1, 1, 8, 6, 2, 6, 6, 0, 2, 2, 2, 2, 8, 6, 6, 3, 6, 0, 3, 3, 3, 3, 8, 6, 6, 6, 4, 0, 4, 4, 1, 4, 5, 8, 8, 8, 6, 5, 1, 1, 0, 1, 8, 6, 6, 6, 6, 0, 6, 1, 1, 1, 8, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 6, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3698_valid : lpqSparseCertificateCheck lpqOrder10Cert3698 = true := by
  decide +kernel

theorem lpqOrder10Cert3698_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3698 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3698_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3698.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3698 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3698 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3698 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3698 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3698 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3698 lpqOrder10Cert3698_semantic_valid) s

theorem lpqOrder10Cert3698_real_primal_bound (x : Fin lpqOrder10Cert3698.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3698 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3698 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3698 lpqOrder10Cert3698_valid x h

def lpqOrder10Cert3699 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10626,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 1, 1, 1, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 7, 6, 3, 7, 0, 3, 3, 3, 3, 5, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 1, 1, 1, 6, 5, 6, 6, 7, 0, 6, 2, 2, 2, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3699_valid : lpqSparseCertificateCheck lpqOrder10Cert3699 = true := by
  decide +kernel

theorem lpqOrder10Cert3699_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3699 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3699_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3699.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3699 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3699 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3699 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3699 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3699 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3699 lpqOrder10Cert3699_semantic_valid) s

theorem lpqOrder10Cert3699_real_primal_bound (x : Fin lpqOrder10Cert3699.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3699 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3699 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3699 lpqOrder10Cert3699_valid x h

def lpqOrder10Cert3700 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10627,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 2, 0, 0, 0, 5, 1, 9, 9, 9, 1, 2, 0, 0, 1, 7, 9, 2, 6, 6, 0, 2, 2, 2, 2, 7, 9, 6, 3, 6, 0, 3, 3, 3, 3, 7, 9, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 7, 7, 7, 5, 2, 0, 0, 0, 7, 9, 6, 6, 6, 0, 6, 2, 2, 2, 7, 5, 7, 7, 7, 0, 2, 7, 0, 0, 8, 5, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3700_valid : lpqSparseCertificateCheck lpqOrder10Cert3700 = true := by
  decide +kernel

theorem lpqOrder10Cert3700_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3700 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3700_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3700.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3700 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3700 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3700 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3700 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3700 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3700 lpqOrder10Cert3700_semantic_valid) s

theorem lpqOrder10Cert3700_real_primal_bound (x : Fin lpqOrder10Cert3700.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3700 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3700 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3700 lpqOrder10Cert3700_valid x h

def lpqOrder10Cert3701 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10628,
  edges := [(0, 5), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 2, 0, 1, 0, 5, 1, 8, 8, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 6, 0, 2, 2, 2, 2, 7, 8, 6, 3, 6, 0, 3, 3, 3, 3, 7, 8, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 7, 7, 7, 5, 2, 0, 1, 0, 7, 8, 6, 6, 6, 0, 6, 2, 2, 2, 7, 5, 7, 7, 7, 0, 2, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 9, 9, 9, 0, 2, 0, 1, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3701_valid : lpqSparseCertificateCheck lpqOrder10Cert3701 = true := by
  decide +kernel

theorem lpqOrder10Cert3701_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3701 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3701_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3701.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3701 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3701 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3701 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3701 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3701 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3701 lpqOrder10Cert3701_semantic_valid) s

theorem lpqOrder10Cert3701_real_primal_bound (x : Fin lpqOrder10Cert3701.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3701 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3701 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3701 lpqOrder10Cert3701_valid x h

def lpqOrder10Cert3702 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10629,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 2, 0, 0, 0, 5, 1, 8, 8, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 6, 0, 2, 2, 2, 2, 7, 8, 6, 3, 6, 0, 3, 3, 3, 3, 7, 8, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 7, 7, 7, 5, 2, 0, 0, 0, 7, 8, 6, 6, 6, 0, 6, 2, 2, 2, 7, 5, 7, 7, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3702_valid : lpqSparseCertificateCheck lpqOrder10Cert3702 = true := by
  decide +kernel

theorem lpqOrder10Cert3702_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3702 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3702_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3702.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3702 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3702 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3702 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3702 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3702 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3702 lpqOrder10Cert3702_semantic_valid) s

theorem lpqOrder10Cert3702_real_primal_bound (x : Fin lpqOrder10Cert3702.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3702 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3702 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3702 lpqOrder10Cert3702_valid x h

def lpqOrder10Cert3703 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10630,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 2, 0, 0, 0, 5, 1, 7, 7, 7, 1, 2, 1, 1, 1, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 3, 3, 7, 7, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 7, 7, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 7, 0, 2, 7, 0, 0, 8, 8, 8, 8, 8, 0, 2, 0, 8, 0, 9, 9, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3703_valid : lpqSparseCertificateCheck lpqOrder10Cert3703 = true := by
  decide +kernel

theorem lpqOrder10Cert3703_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3703 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3703_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3703.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3703 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3703 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3703 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3703 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3703 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3703 lpqOrder10Cert3703_semantic_valid) s

theorem lpqOrder10Cert3703_real_primal_bound (x : Fin lpqOrder10Cert3703.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3703 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3703 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3703 lpqOrder10Cert3703_valid x h

def lpqOrder10Cert3704 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10639,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 1, 0, 1, 1, 7, 8, 2, 7, 7, 0, 0, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3704_valid : lpqSparseCertificateCheck lpqOrder10Cert3704 = true := by
  decide +kernel

theorem lpqOrder10Cert3704_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3704 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3704_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3704.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3704 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3704 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3704 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3704 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3704 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3704 lpqOrder10Cert3704_semantic_valid) s

theorem lpqOrder10Cert3704_real_primal_bound (x : Fin lpqOrder10Cert3704.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3704 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3704 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3704 lpqOrder10Cert3704_valid x h

def lpqOrder10Cert3705 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10640,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 6, 6, 8, 1, 1, 1, 1, 0, 6, 6, 2, 6, 8, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 6, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3705_valid : lpqSparseCertificateCheck lpqOrder10Cert3705 = true := by
  decide +kernel

theorem lpqOrder10Cert3705_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3705 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3705_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3705.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3705 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3705 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3705 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3705 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3705 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3705 lpqOrder10Cert3705_semantic_valid) s

theorem lpqOrder10Cert3705_real_primal_bound (x : Fin lpqOrder10Cert3705.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3705 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3705 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3705 lpqOrder10Cert3705_valid x h

def lpqOrder10Cert3706 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10641,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 6, 6, 7, 1, 1, 1, 1, 0, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3706_valid : lpqSparseCertificateCheck lpqOrder10Cert3706 = true := by
  decide +kernel

theorem lpqOrder10Cert3706_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3706 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3706_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3706.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3706 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3706 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3706 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3706 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3706 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3706 lpqOrder10Cert3706_semantic_valid) s

theorem lpqOrder10Cert3706_real_primal_bound (x : Fin lpqOrder10Cert3706.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3706 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3706 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3706 lpqOrder10Cert3706_valid x h

def lpqOrder10Cert3707 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10642,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 6, 0, 2, 2, 2, 2, 6, 7, 6, 3, 6, 0, 3, 3, 3, 3, 6, 8, 6, 6, 4, 0, 4, 0, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 0, 0, 6, 5, 6, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 6, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3707_valid : lpqSparseCertificateCheck lpqOrder10Cert3707 = true := by
  decide +kernel

theorem lpqOrder10Cert3707_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3707 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3707_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3707.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3707 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3707 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3707 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3707 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3707 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3707 lpqOrder10Cert3707_semantic_valid) s

theorem lpqOrder10Cert3707_real_primal_bound (x : Fin lpqOrder10Cert3707.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3707 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3707 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3707 lpqOrder10Cert3707_valid x h

def lpqOrder10Cert3708 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10643,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 6, 0, 2, 2, 2, 2, 6, 8, 6, 3, 6, 0, 3, 3, 3, 3, 6, 8, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 0, 0, 6, 5, 6, 6, 6, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3708_valid : lpqSparseCertificateCheck lpqOrder10Cert3708 = true := by
  decide +kernel

theorem lpqOrder10Cert3708_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3708 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3708_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3708.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3708 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3708 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3708 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3708 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3708 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3708 lpqOrder10Cert3708_semantic_valid) s

theorem lpqOrder10Cert3708_real_primal_bound (x : Fin lpqOrder10Cert3708.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3708 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3708 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3708 lpqOrder10Cert3708_valid x h

def lpqOrder10Cert3709 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10644,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 6, 0, 2, 2, 2, 2, 6, 8, 6, 3, 6, 0, 3, 3, 3, 3, 6, 8, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 1, 0, 6, 5, 6, 6, 6, 0, 6, 0, 2, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3709_valid : lpqSparseCertificateCheck lpqOrder10Cert3709 = true := by
  decide +kernel

theorem lpqOrder10Cert3709_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3709 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3709_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3709.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3709 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3709 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3709 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3709 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3709 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3709 lpqOrder10Cert3709_semantic_valid) s

theorem lpqOrder10Cert3709_real_primal_bound (x : Fin lpqOrder10Cert3709.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3709 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3709 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3709 lpqOrder10Cert3709_valid x h

def lpqOrder10Cert3710 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10645,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 6, 0, 2, 2, 2, 2, 6, 8, 6, 3, 6, 0, 3, 3, 3, 3, 6, 8, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 1, 0, 6, 5, 6, 6, 6, 0, 6, 0, 2, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3710_valid : lpqSparseCertificateCheck lpqOrder10Cert3710 = true := by
  decide +kernel

theorem lpqOrder10Cert3710_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3710 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3710_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3710.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3710 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3710 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3710 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3710 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3710 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3710 lpqOrder10Cert3710_semantic_valid) s

theorem lpqOrder10Cert3710_real_primal_bound (x : Fin lpqOrder10Cert3710.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3710 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3710 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3710 lpqOrder10Cert3710_valid x h

def lpqOrder10Cert3711 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10646,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 3, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 1, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 6, 0, 2, 2, 2, 2, 6, 7, 6, 3, 6, 0, 3, 3, 3, 3, 6, 7, 6, 6, 4, 0, 4, 4, 0, 0, 5, 5, 6, 6, 6, 5, 0, 1, 0, 0, 6, 5, 6, 6, 6, 0, 6, 2, 0, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 8, 8, 8, 8, 6, 0, 0, 1, 8, 0, 9, 9, 9, 9, 6, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3711_valid : lpqSparseCertificateCheck lpqOrder10Cert3711 = true := by
  decide +kernel

theorem lpqOrder10Cert3711_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3711 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3711_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3711.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3711 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3711 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3711 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3711 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3711 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3711 lpqOrder10Cert3711_semantic_valid) s

theorem lpqOrder10Cert3711_real_primal_bound (x : Fin lpqOrder10Cert3711.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3711 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3711 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3711 lpqOrder10Cert3711_valid x h

def lpqOrder10Cert3712 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10647,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 6, 6, 0, 2, 2, 2, 2, 6, 7, 6, 3, 6, 0, 3, 3, 3, 3, 6, 8, 6, 6, 4, 0, 4, 0, 4, 4, 5, 5, 6, 6, 6, 5, 0, 0, 0, 1, 6, 5, 6, 6, 6, 0, 6, 0, 0, 2, 7, 7, 7, 7, 6, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3712_valid : lpqSparseCertificateCheck lpqOrder10Cert3712 = true := by
  decide +kernel

theorem lpqOrder10Cert3712_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3712 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3712_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3712.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3712 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3712 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3712 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3712 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3712 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3712 lpqOrder10Cert3712_semantic_valid) s

theorem lpqOrder10Cert3712_real_primal_bound (x : Fin lpqOrder10Cert3712.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3712 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3712 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3712 lpqOrder10Cert3712_valid x h

def lpqOrder10Cert3713 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10648,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 1, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 6, 0, 2, 2, 2, 2, 6, 7, 6, 3, 6, 0, 3, 3, 3, 3, 6, 7, 6, 6, 4, 0, 4, 4, 4, 4, 5, 5, 6, 6, 6, 5, 0, 1, 0, 0, 6, 5, 6, 6, 6, 0, 6, 2, 0, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3713_valid : lpqSparseCertificateCheck lpqOrder10Cert3713 = true := by
  decide +kernel

theorem lpqOrder10Cert3713_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3713 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3713_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3713.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3713 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3713 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3713 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3713 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3713 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3713 lpqOrder10Cert3713_semantic_valid) s

theorem lpqOrder10Cert3713_real_primal_bound (x : Fin lpqOrder10Cert3713.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3713 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3713 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3713 lpqOrder10Cert3713_valid x h

def lpqOrder10Cert3714 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10755,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 7, 0, 0, 0, 0, 0, 5, 1, 7, 7, 7, 1, 1, 1, 1, 1, 7, 7, 2, 7, 7, 0, 0, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3714_valid : lpqSparseCertificateCheck lpqOrder10Cert3714 = true := by
  decide +kernel

theorem lpqOrder10Cert3714_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3714 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3714_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3714.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3714 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3714 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3714 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3714 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3714 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3714 lpqOrder10Cert3714_semantic_valid) s

theorem lpqOrder10Cert3714_real_primal_bound (x : Fin lpqOrder10Cert3714.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3714 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3714 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3714 lpqOrder10Cert3714_valid x h

def lpqOrder10Cert3715 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10757,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3715_valid : lpqSparseCertificateCheck lpqOrder10Cert3715 = true := by
  decide +kernel

theorem lpqOrder10Cert3715_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3715 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3715_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3715.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3715 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3715 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3715 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3715 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3715 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3715 lpqOrder10Cert3715_semantic_valid) s

theorem lpqOrder10Cert3715_real_primal_bound (x : Fin lpqOrder10Cert3715.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3715 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3715 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3715 lpqOrder10Cert3715_valid x h

def lpqOrder10Cert3716 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10758,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 1, 1, 1, 3, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 6, 6, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 6, 0, 3, 3, 3, 0, 6, 6, 7, 6, 4, 0, 4, 4, 4, 0, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 6, 5, 6, 6, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 6, 6, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3716_valid : lpqSparseCertificateCheck lpqOrder10Cert3716 = true := by
  decide +kernel

theorem lpqOrder10Cert3716_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3716 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3716_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3716.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3716 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3716 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3716 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3716 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3716 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3716 lpqOrder10Cert3716_semantic_valid) s

theorem lpqOrder10Cert3716_real_primal_bound (x : Fin lpqOrder10Cert3716.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3716 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3716 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3716 lpqOrder10Cert3716_valid x h

def lpqOrder10Cert3717 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10759,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 7, 7, 0, 0, 0, 0, 0, 5, 1, 5, 7, 7, 1, 1, 1, 1, 0, 5, 5, 2, 8, 8, 2, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 5, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3717_valid : lpqSparseCertificateCheck lpqOrder10Cert3717 = true := by
  decide +kernel

theorem lpqOrder10Cert3717_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3717 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3717_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3717.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3717 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3717 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3717 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3717 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3717 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3717 lpqOrder10Cert3717_semantic_valid) s

theorem lpqOrder10Cert3717_real_primal_bound (x : Fin lpqOrder10Cert3717.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3717 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3717 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3717 lpqOrder10Cert3717_valid x h

def lpqOrder10Cert3718 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10760,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 7, 7, 0, 0, 0, 0, 0, 5, 1, 5, 7, 7, 1, 1, 1, 1, 1, 5, 5, 2, 8, 8, 2, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 5, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3718_valid : lpqSparseCertificateCheck lpqOrder10Cert3718 = true := by
  decide +kernel

theorem lpqOrder10Cert3718_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3718 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3718_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3718.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3718 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3718 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3718 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3718 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3718 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3718 lpqOrder10Cert3718_semantic_valid) s

theorem lpqOrder10Cert3718_real_primal_bound (x : Fin lpqOrder10Cert3718.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3718 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3718 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3718 lpqOrder10Cert3718_valid x h

def lpqOrder10Cert3719 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10761,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 7, 7, 0, 0, 0, 0, 0, 5, 1, 5, 7, 7, 1, 1, 1, 1, 1, 5, 5, 2, 7, 7, 2, 2, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3719_valid : lpqSparseCertificateCheck lpqOrder10Cert3719 = true := by
  decide +kernel

theorem lpqOrder10Cert3719_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3719 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3719_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3719.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3719 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3719 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3719 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3719 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3719 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3719 lpqOrder10Cert3719_semantic_valid) s

theorem lpqOrder10Cert3719_real_primal_bound (x : Fin lpqOrder10Cert3719.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3719 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3719 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3719 lpqOrder10Cert3719_valid x h

def lpqOrder10Cert3720 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10762,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 0, 0, 0, 1, 1, 6, 1, 6, 7, 7, 0, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 7, 7, 5, 0, 0, 1, 1, 6, 6, 6, 7, 7, 0, 6, 0, 1, 1, 7, 7, 6, 7, 7, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 8), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3720_valid : lpqSparseCertificateCheck lpqOrder10Cert3720 = true := by
  decide +kernel

theorem lpqOrder10Cert3720_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3720 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3720_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3720.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3720 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3720 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3720 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3720 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3720 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3720 lpqOrder10Cert3720_semantic_valid) s

theorem lpqOrder10Cert3720_real_primal_bound (x : Fin lpqOrder10Cert3720.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3720 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3720 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3720 lpqOrder10Cert3720_valid x h

def lpqOrder10Cert3721 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10763,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 1, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 1, 6, 5, 6, 7, 7, 0, 6, 0, 2, 2, 7, 7, 6, 7, 7, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3721_valid : lpqSparseCertificateCheck lpqOrder10Cert3721 = true := by
  decide +kernel

theorem lpqOrder10Cert3721_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3721 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3721_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3721.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3721 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3721 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3721 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3721 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3721 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3721 lpqOrder10Cert3721_semantic_valid) s

theorem lpqOrder10Cert3721_real_primal_bound (x : Fin lpqOrder10Cert3721.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3721 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3721 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3721 lpqOrder10Cert3721_valid x h

def lpqOrder10Cert3722 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10764,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 1, 5, 1, 8, 8, 7, 1, 0, 1, 1, 1, 6, 8, 2, 6, 8, 0, 2, 0, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 8, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 1, 6, 5, 6, 6, 7, 0, 6, 0, 2, 2, 7, 7, 6, 6, 7, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3722_valid : lpqSparseCertificateCheck lpqOrder10Cert3722 = true := by
  decide +kernel

theorem lpqOrder10Cert3722_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3722 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3722_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3722.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3722 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3722 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3722 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3722 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3722 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3722 lpqOrder10Cert3722_semantic_valid) s

theorem lpqOrder10Cert3722_real_primal_bound (x : Fin lpqOrder10Cert3722.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3722 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3722 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3722 lpqOrder10Cert3722_valid x h

def lpqOrder10Cert3723 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10765,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 8, 0, 2, 0, 0, 0, 5, 1, 7, 8, 8, 1, 2, 1, 1, 0, 7, 7, 2, 6, 6, 0, 2, 2, 3, 2, 8, 8, 6, 3, 6, 0, 3, 2, 3, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 8, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 3, 2, 7, 7, 7, 8, 8, 0, 2, 7, 0, 0, 8, 8, 7, 8, 8, 0, 3, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3723_valid : lpqSparseCertificateCheck lpqOrder10Cert3723 = true := by
  decide +kernel

theorem lpqOrder10Cert3723_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3723 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3723_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3723.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3723 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3723 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3723 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3723 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3723 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3723 lpqOrder10Cert3723_semantic_valid) s

theorem lpqOrder10Cert3723_real_primal_bound (x : Fin lpqOrder10Cert3723.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3723 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3723 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3723 lpqOrder10Cert3723_valid x h

def lpqOrder10Cert3724 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10766,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 8, 0, 0, 0, 0, 2, 5, 1, 5, 6, 8, 1, 1, 1, 1, 2, 5, 5, 2, 8, 8, 2, 0, 2, 2, 2, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 5, 6, 8, 5, 0, 0, 0, 2, 6, 6, 5, 6, 8, 0, 6, 0, 0, 3, 7, 7, 7, 6, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 5, 5, 9, 9, 9, 2, 3, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3724_valid : lpqSparseCertificateCheck lpqOrder10Cert3724 = true := by
  decide +kernel

theorem lpqOrder10Cert3724_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3724 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3724_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3724.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3724 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3724 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3724 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3724 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3724 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3724 lpqOrder10Cert3724_semantic_valid) s

theorem lpqOrder10Cert3724_real_primal_bound (x : Fin lpqOrder10Cert3724.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3724 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3724 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3724 lpqOrder10Cert3724_valid x h

def lpqOrder10Cert3725 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10769,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 0, 6, 6, 2, 6, 7, 9, 2, 2, 2, 0, 6, 6, 6, 3, 9, 9, 3, 0, 3, 3, 7, 7, 7, 9, 4, 9, 0, 4, 0, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3725_valid : lpqSparseCertificateCheck lpqOrder10Cert3725 = true := by
  decide +kernel

theorem lpqOrder10Cert3725_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3725 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3725_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3725.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3725 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3725 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3725 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3725 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3725 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3725 lpqOrder10Cert3725_semantic_valid) s

theorem lpqOrder10Cert3725_real_primal_bound (x : Fin lpqOrder10Cert3725.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3725 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3725 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3725 lpqOrder10Cert3725_valid x h

def lpqOrder10Cert3726 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10771,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 0, 1, 0, 0, 0, 7, 1, 6, 6, 7, 0, 1, 1, 1, 2, 7, 6, 2, 6, 7, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 7, 7, 8, 7, 5, 1, 0, 0, 0, 7, 6, 6, 6, 7, 0, 6, 1, 1, 2, 7, 7, 7, 8, 7, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 7, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3726_valid : lpqSparseCertificateCheck lpqOrder10Cert3726 = true := by
  decide +kernel

theorem lpqOrder10Cert3726_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3726 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3726_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3726.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3726 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3726 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3726 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3726 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3726 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3726 lpqOrder10Cert3726_semantic_valid) s

theorem lpqOrder10Cert3726_real_primal_bound (x : Fin lpqOrder10Cert3726.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3726 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3726 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3726 lpqOrder10Cert3726_valid x h

def lpqOrder10Cert3727 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10772,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 9, 0, 0, 0, 1, 0, 5, 1, 5, 6, 9, 1, 1, 0, 1, 1, 5, 5, 2, 7, 9, 2, 0, 2, 2, 2, 6, 6, 7, 3, 9, 0, 3, 3, 3, 3, 9, 9, 9, 9, 4, 0, 0, 0, 1, 4, 5, 5, 5, 6, 9, 5, 0, 0, 1, 0, 6, 6, 5, 6, 9, 0, 6, 0, 1, 0, 7, 5, 7, 7, 9, 0, 0, 7, 2, 0, 5, 8, 8, 8, 9, 1, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3727_valid : lpqSparseCertificateCheck lpqOrder10Cert3727 = true := by
  decide +kernel

theorem lpqOrder10Cert3727_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3727 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3727_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3727.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3727 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3727 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3727 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3727 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3727 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3727 lpqOrder10Cert3727_semantic_valid) s

theorem lpqOrder10Cert3727_real_primal_bound (x : Fin lpqOrder10Cert3727.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3727 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3727 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3727 lpqOrder10Cert3727_valid x h

def lpqOrder10Cert3728 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10773,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 7, 0, 1, 0, 0, 1, 7, 1, 6, 6, 7, 0, 1, 1, 1, 1, 7, 6, 2, 6, 7, 0, 2, 2, 1, 2, 8, 6, 6, 3, 8, 0, 3, 1, 3, 3, 7, 7, 7, 8, 4, 0, 1, 4, 4, 4, 5, 7, 7, 8, 7, 5, 1, 0, 0, 1, 7, 6, 6, 6, 7, 0, 6, 1, 1, 1, 7, 7, 7, 8, 7, 0, 1, 7, 0, 1, 8, 8, 7, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3728_valid : lpqSparseCertificateCheck lpqOrder10Cert3728 = true := by
  decide +kernel

theorem lpqOrder10Cert3728_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3728 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3728_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3728.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3728 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3728 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3728 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3728 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3728 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3728 lpqOrder10Cert3728_semantic_valid) s

theorem lpqOrder10Cert3728_real_primal_bound (x : Fin lpqOrder10Cert3728.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3728 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3728 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3728 lpqOrder10Cert3728_valid x h

def lpqOrder10Cert3729 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10774,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 8, 7, 0, 2, 0, 0, 0, 5, 1, 7, 8, 7, 1, 2, 1, 1, 0, 7, 7, 2, 6, 7, 0, 2, 2, 3, 2, 8, 8, 6, 3, 8, 0, 3, 2, 3, 3, 7, 7, 7, 8, 4, 0, 2, 4, 4, 4, 5, 5, 7, 8, 7, 5, 2, 0, 0, 0, 7, 7, 6, 6, 7, 0, 6, 2, 3, 2, 7, 7, 7, 8, 7, 0, 2, 7, 0, 0, 8, 8, 7, 8, 8, 0, 3, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3729_valid : lpqSparseCertificateCheck lpqOrder10Cert3729 = true := by
  decide +kernel

theorem lpqOrder10Cert3729_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3729 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3729_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3729.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3729 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3729 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3729 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3729 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3729 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3729 lpqOrder10Cert3729_semantic_valid) s

theorem lpqOrder10Cert3729_real_primal_bound (x : Fin lpqOrder10Cert3729.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3729 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3729 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3729 lpqOrder10Cert3729_valid x h

def lpqOrder10Cert3730 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10775,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 0, 6, 7, 2, 6, 7, 0, 2, 2, 0, 2, 6, 8, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 0, 6, 5, 6, 6, 8, 0, 6, 2, 0, 0, 5, 7, 7, 8, 7, 1, 2, 7, 1, 2, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 2, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3730_valid : lpqSparseCertificateCheck lpqOrder10Cert3730 = true := by
  decide +kernel

theorem lpqOrder10Cert3730_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3730 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3730_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3730.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3730 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3730 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3730 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3730 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3730 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3730 lpqOrder10Cert3730_semantic_valid) s

theorem lpqOrder10Cert3730_real_primal_bound (x : Fin lpqOrder10Cert3730.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3730 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3730 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3730 lpqOrder10Cert3730_valid x h

def lpqOrder10Cert3731 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10776,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 8, 9, 8, 1, 2, 0, 1, 1, 7, 8, 2, 6, 6, 0, 2, 2, 2, 3, 7, 9, 6, 3, 6, 0, 3, 3, 2, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 8, 6, 6, 6, 0, 6, 2, 2, 3, 7, 5, 7, 7, 8, 0, 2, 7, 0, 0, 8, 8, 8, 7, 8, 0, 2, 0, 8, 0, 9, 9, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3731_valid : lpqSparseCertificateCheck lpqOrder10Cert3731 = true := by
  decide +kernel

theorem lpqOrder10Cert3731_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3731 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3731_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3731.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3731 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3731 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3731 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3731 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3731 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3731 lpqOrder10Cert3731_semantic_valid) s

theorem lpqOrder10Cert3731_real_primal_bound (x : Fin lpqOrder10Cert3731.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3731 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3731 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3731 lpqOrder10Cert3731_valid x h

def lpqOrder10Cert3732 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10777,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 8, 0, 0, 0, 0, 1, 5, 1, 5, 6, 8, 1, 1, 0, 1, 1, 5, 5, 2, 7, 8, 2, 0, 2, 2, 2, 6, 6, 7, 3, 8, 0, 3, 3, 3, 1, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 5, 6, 8, 5, 0, 0, 0, 1, 6, 6, 5, 6, 8, 0, 6, 0, 0, 1, 7, 5, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 6, 9, 1, 1, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3732_valid : lpqSparseCertificateCheck lpqOrder10Cert3732 = true := by
  decide +kernel

theorem lpqOrder10Cert3732_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3732 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3732_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3732.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3732 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3732 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3732 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3732 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3732 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3732 lpqOrder10Cert3732_semantic_valid) s

theorem lpqOrder10Cert3732_real_primal_bound (x : Fin lpqOrder10Cert3732.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3732 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3732 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3732 lpqOrder10Cert3732_valid x h

def lpqOrder10Cert3733 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10779,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 0, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 9, 0, 4, 4, 0, 9, 6, 9, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(1, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3733_valid : lpqSparseCertificateCheck lpqOrder10Cert3733 = true := by
  decide +kernel

theorem lpqOrder10Cert3733_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3733 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3733_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3733.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3733 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3733 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3733 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3733 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3733 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3733 lpqOrder10Cert3733_semantic_valid) s

theorem lpqOrder10Cert3733_real_primal_bound (x : Fin lpqOrder10Cert3733.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3733 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3733 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3733 lpqOrder10Cert3733_valid x h

def lpqOrder10Cert3734 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10780,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 6, 6, 0, 1, 1, 1, 1, 7, 6, 2, 6, 6, 0, 2, 2, 2, 1, 7, 6, 6, 3, 6, 0, 3, 3, 1, 3, 8, 6, 6, 6, 4, 0, 4, 1, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 6, 6, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 7, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3734_valid : lpqSparseCertificateCheck lpqOrder10Cert3734 = true := by
  decide +kernel

theorem lpqOrder10Cert3734_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3734 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3734_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3734.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3734 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3734 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3734 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3734 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3734 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3734 lpqOrder10Cert3734_semantic_valid) s

theorem lpqOrder10Cert3734_real_primal_bound (x : Fin lpqOrder10Cert3734.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3734 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3734 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3734 lpqOrder10Cert3734_valid x h

def lpqOrder10Cert3735 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10781,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 7, 7, 6, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3735_valid : lpqSparseCertificateCheck lpqOrder10Cert3735 = true := by
  decide +kernel

theorem lpqOrder10Cert3735_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3735 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3735_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3735.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3735 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3735 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3735 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3735 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3735 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3735 lpqOrder10Cert3735_semantic_valid) s

theorem lpqOrder10Cert3735_real_primal_bound (x : Fin lpqOrder10Cert3735.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3735 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3735 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3735 lpqOrder10Cert3735_valid x h

def lpqOrder10Cert3736 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10782,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 7, 7, 8, 1, 2, 1, 1, 1, 7, 7, 2, 6, 6, 0, 2, 2, 2, 3, 7, 7, 6, 3, 6, 0, 3, 3, 2, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 3, 7, 7, 7, 7, 8, 0, 2, 7, 0, 0, 8, 8, 8, 7, 8, 0, 2, 0, 8, 0, 9, 9, 7, 9, 9, 0, 3, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3736_valid : lpqSparseCertificateCheck lpqOrder10Cert3736 = true := by
  decide +kernel

theorem lpqOrder10Cert3736_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3736 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3736_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3736.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3736 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3736 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3736 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3736 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3736 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3736 lpqOrder10Cert3736_semantic_valid) s

theorem lpqOrder10Cert3736_real_primal_bound (x : Fin lpqOrder10Cert3736.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3736 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3736 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3736 lpqOrder10Cert3736_valid x h

def lpqOrder10Cert3737 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10783,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 9, 0, 0, 0, 1, 0, 5, 1, 5, 6, 8, 1, 1, 0, 1, 1, 5, 5, 2, 7, 8, 2, 0, 2, 2, 2, 6, 6, 7, 3, 8, 0, 3, 3, 3, 3, 9, 8, 8, 8, 4, 1, 1, 2, 4, 4, 5, 5, 5, 6, 9, 5, 0, 0, 1, 0, 6, 6, 5, 6, 9, 0, 6, 0, 1, 0, 7, 5, 7, 7, 9, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3737_valid : lpqSparseCertificateCheck lpqOrder10Cert3737 = true := by
  decide +kernel

theorem lpqOrder10Cert3737_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3737 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3737_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3737.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3737 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3737 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3737 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3737 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3737 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3737 lpqOrder10Cert3737_semantic_valid) s

theorem lpqOrder10Cert3737_real_primal_bound (x : Fin lpqOrder10Cert3737.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3737 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3737 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3737 lpqOrder10Cert3737_valid x h

def lpqOrder10Cert3738 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10785,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 0, 0, 0, 0, 0, 6, 1, 6, 6, 7, 0, 1, 1, 1, 1, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 6, 6, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3738_valid : lpqSparseCertificateCheck lpqOrder10Cert3738 = true := by
  decide +kernel

theorem lpqOrder10Cert3738_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3738 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3738_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3738.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3738 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3738 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3738 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3738 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3738 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3738 lpqOrder10Cert3738_semantic_valid) s

theorem lpqOrder10Cert3738_real_primal_bound (x : Fin lpqOrder10Cert3738.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3738 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3738 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3738 lpqOrder10Cert3738_valid x h

def lpqOrder10Cert3739 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10786,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 1, 6, 5, 6, 6, 7, 0, 6, 0, 2, 2, 7, 5, 7, 6, 7, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 5, 9, 9, 9, 9, 1, 2, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3739_valid : lpqSparseCertificateCheck lpqOrder10Cert3739 = true := by
  decide +kernel

theorem lpqOrder10Cert3739_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3739 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3739_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3739.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3739 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3739 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3739 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3739 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3739 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3739 lpqOrder10Cert3739_semantic_valid) s

theorem lpqOrder10Cert3739_real_primal_bound (x : Fin lpqOrder10Cert3739.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3739 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3739 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3739 lpqOrder10Cert3739_valid x h

def lpqOrder10Cert3740 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10787,
  edges := [(0, 4), (0, 5), (0, 7), (1, 4), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 2, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 3, 3, 0],
  parents := [0, 4, 7, 7, 0, 0, 9, 0, 1, 4, 4, 1, 8, 8, 1, 1, 9, 0, 1, 4, 7, 8, 2, 6, 9, 9, 2, 2, 2, 6, 7, 8, 6, 3, 9, 9, 3, 3, 3, 6, 4, 4, 7, 7, 4, 0, 9, 0, 1, 4, 5, 5, 7, 7, 0, 5, 9, 0, 1, 5, 7, 8, 6, 6, 9, 9, 6, 2, 2, 6, 7, 4, 7, 7, 0, 0, 2, 7, 2, 4, 4, 8, 8, 8, 1, 1, 2, 2, 8, 4, 4, 4, 6, 6, 9, 9, 9, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3740_valid : lpqSparseCertificateCheck lpqOrder10Cert3740 = true := by
  decide +kernel

theorem lpqOrder10Cert3740_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3740 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3740_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3740.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3740 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3740 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3740 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3740 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3740 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3740 lpqOrder10Cert3740_semantic_valid) s

theorem lpqOrder10Cert3740_real_primal_bound (x : Fin lpqOrder10Cert3740.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3740 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3740 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3740 lpqOrder10Cert3740_valid x h

def lpqOrder10Cert3741 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10788,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 1, 0, 1, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 7, 9, 2, 0, 2, 0, 2, 6, 7, 7, 3, 6, 0, 3, 3, 3, 4, 6, 8, 9, 6, 4, 0, 4, 3, 4, 4, 5, 5, 5, 6, 6, 5, 0, 1, 0, 1, 6, 5, 5, 6, 6, 0, 6, 3, 0, 4, 5, 7, 7, 7, 8, 1, 3, 7, 1, 1, 8, 8, 5, 8, 8, 0, 0, 1, 8, 1, 5, 9, 9, 7, 9, 1, 4, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3741_valid : lpqSparseCertificateCheck lpqOrder10Cert3741 = true := by
  decide +kernel

theorem lpqOrder10Cert3741_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3741 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3741_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3741.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3741 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3741 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3741 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3741 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3741 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3741 lpqOrder10Cert3741_semantic_valid) s

theorem lpqOrder10Cert3741_real_primal_bound (x : Fin lpqOrder10Cert3741.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3741 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3741 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3741 lpqOrder10Cert3741_valid x h

def lpqOrder10Cert3742 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10789,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 2, 5, 1, 5, 6, 7, 1, 1, 1, 1, 2, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 7, 7, 8, 8, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 2, 6, 6, 5, 6, 7, 0, 6, 0, 0, 3, 7, 7, 5, 6, 7, 0, 0, 7, 0, 4, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 5, 5, 9, 9, 9, 2, 3, 4, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3742_valid : lpqSparseCertificateCheck lpqOrder10Cert3742 = true := by
  decide +kernel

theorem lpqOrder10Cert3742_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3742 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3742_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3742.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3742 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3742 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3742 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3742 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3742 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3742 lpqOrder10Cert3742_semantic_valid) s

theorem lpqOrder10Cert3742_real_primal_bound (x : Fin lpqOrder10Cert3742.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3742 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3742 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3742 lpqOrder10Cert3742_valid x h

def lpqOrder10Cert3743 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10790,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 0, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 9, 9, 3, 0, 0, 3, 7, 7, 7, 9, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 6, 7, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3743_valid : lpqSparseCertificateCheck lpqOrder10Cert3743 = true := by
  decide +kernel

theorem lpqOrder10Cert3743_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3743 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3743_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3743.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3743 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3743 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3743 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3743 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3743 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3743 lpqOrder10Cert3743_semantic_valid) s

theorem lpqOrder10Cert3743_real_primal_bound (x : Fin lpqOrder10Cert3743.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3743 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3743 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3743 lpqOrder10Cert3743_valid x h

end Erdos23
