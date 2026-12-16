module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1728 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4528,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1728_valid : lpqSparseCertificateCheck lpqOrder10Cert1728 = true := by
  decide +kernel

theorem lpqOrder10Cert1728_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1728 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1728_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1728.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1728 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1728 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1728 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1728 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1728 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1728 lpqOrder10Cert1728_semantic_valid) s

theorem lpqOrder10Cert1728_real_primal_bound (x : Fin lpqOrder10Cert1728.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1728 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1728 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1728 lpqOrder10Cert1728_valid x h

def lpqOrder10Cert1729 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4529,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 1, 6, 6, 2, 8, 8, 8, 2, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1729_valid : lpqSparseCertificateCheck lpqOrder10Cert1729 = true := by
  decide +kernel

theorem lpqOrder10Cert1729_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1729 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1729_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1729.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1729 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1729 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1729 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1729 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1729 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1729 lpqOrder10Cert1729_semantic_valid) s

theorem lpqOrder10Cert1729_real_primal_bound (x : Fin lpqOrder10Cert1729.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1729 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1729 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1729 lpqOrder10Cert1729_valid x h

def lpqOrder10Cert1730 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4533,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 6, 6, 6, 1, 6, 8, 8, 8, 1, 1, 6, 6, 6, 6, 2, 8, 8, 8, 2, 2, 6, 6, 6, 6, 6, 3, 8, 8, 8, 8, 3, 3, 6, 6, 6, 8, 4, 8, 8, 8, 4, 4, 6, 6, 6, 8, 8, 5, 8, 8, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 0, 7, 7, 7, 6, 6, 6, 8, 8, 8, 8, 8, 8, 3, 6, 6, 6, 9, 9, 9, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1730_valid : lpqSparseCertificateCheck lpqOrder10Cert1730 = true := by
  decide +kernel

theorem lpqOrder10Cert1730_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1730 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1730_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1730.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1730 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1730 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1730 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1730 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1730 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1730 lpqOrder10Cert1730_semantic_valid) s

theorem lpqOrder10Cert1730_real_primal_bound (x : Fin lpqOrder10Cert1730.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1730 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1730 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1730 lpqOrder10Cert1730_valid x h

def lpqOrder10Cert1731 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4538,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 2, 0, 0, 8, 8, 6, 3, 8, 9, 0, 0, 3, 0, 8, 8, 6, 8, 4, 9, 0, 0, 4, 0, 9, 9, 6, 8, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 8, 8, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1731_valid : lpqSparseCertificateCheck lpqOrder10Cert1731 = true := by
  decide +kernel

theorem lpqOrder10Cert1731_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1731 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1731_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1731.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1731 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1731 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1731 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1731 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1731 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1731 lpqOrder10Cert1731_semantic_valid) s

theorem lpqOrder10Cert1731_real_primal_bound (x : Fin lpqOrder10Cert1731.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1731 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1731 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1731 lpqOrder10Cert1731_valid x h

def lpqOrder10Cert1732 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4539,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 2, 1, 1, 3, 1, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 2, 0, 2, 8, 8, 6, 3, 8, 9, 0, 0, 3, 0, 8, 8, 6, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 8, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1732_valid : lpqSparseCertificateCheck lpqOrder10Cert1732 = true := by
  decide +kernel

theorem lpqOrder10Cert1732_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1732 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1732_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1732.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1732 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1732 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1732 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1732 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1732 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1732 lpqOrder10Cert1732_semantic_valid) s

theorem lpqOrder10Cert1732_real_primal_bound (x : Fin lpqOrder10Cert1732.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1732 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1732 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1732 lpqOrder10Cert1732_valid x h

def lpqOrder10Cert1733 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4540,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 6, 8, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 8, 8, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1733_valid : lpqSparseCertificateCheck lpqOrder10Cert1733 = true := by
  decide +kernel

theorem lpqOrder10Cert1733_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1733 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1733_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1733.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1733 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1733 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1733 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1733 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1733 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1733 lpqOrder10Cert1733_semantic_valid) s

theorem lpqOrder10Cert1733_real_primal_bound (x : Fin lpqOrder10Cert1733.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1733 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1733 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1733 lpqOrder10Cert1733_valid x h

def lpqOrder10Cert1734 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4541,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 1, 6, 6, 2, 8, 8, 8, 2, 2, 0, 0, 8, 8, 6, 3, 8, 8, 0, 0, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 0, 8, 8, 6, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 8, 8, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1734_valid : lpqSparseCertificateCheck lpqOrder10Cert1734 = true := by
  decide +kernel

theorem lpqOrder10Cert1734_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1734 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1734_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1734.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1734 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1734 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1734 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1734 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1734 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1734 lpqOrder10Cert1734_semantic_valid) s

theorem lpqOrder10Cert1734_real_primal_bound (x : Fin lpqOrder10Cert1734.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1734 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1734 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1734 lpqOrder10Cert1734_valid x h

def lpqOrder10Cert1735 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4542,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 1, 2, 2, 0, 2, 4, 4, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 3, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 1, 6, 1, 6, 9, 8, 8, 1, 1, 0, 1, 6, 6, 2, 9, 8, 8, 2, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 6, 6, 8, 4, 8, 0, 0, 4, 3, 8, 6, 6, 8, 8, 5, 0, 0, 5, 3, 6, 6, 6, 8, 8, 8, 6, 0, 0, 1, 7, 7, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 6, 8, 8, 8, 0, 0, 8, 3, 6, 9, 9, 9, 8, 8, 1, 1, 3, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1735_valid : lpqSparseCertificateCheck lpqOrder10Cert1735 = true := by
  decide +kernel

theorem lpqOrder10Cert1735_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1735 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1735_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1735.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1735 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1735 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1735 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1735 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1735 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1735 lpqOrder10Cert1735_semantic_valid) s

theorem lpqOrder10Cert1735_real_primal_bound (x : Fin lpqOrder10Cert1735.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1735 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1735 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1735 lpqOrder10Cert1735_valid x h

def lpqOrder10Cert1736 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4543,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 0, 6, 6, 2, 9, 8, 8, 2, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 0, 8, 8, 6, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1736_valid : lpqSparseCertificateCheck lpqOrder10Cert1736 = true := by
  decide +kernel

theorem lpqOrder10Cert1736_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1736 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1736_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1736.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1736 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1736 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1736 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1736 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1736 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1736 lpqOrder10Cert1736_semantic_valid) s

theorem lpqOrder10Cert1736_real_primal_bound (x : Fin lpqOrder10Cert1736.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1736 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1736 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1736 lpqOrder10Cert1736_valid x h

def lpqOrder10Cert1737 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4544,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 0, 0, 6, 1, 6, 8, 8, 8, 1, 1, 1, 1, 6, 6, 2, 8, 8, 8, 2, 2, 2, 0, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 0, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 8, 8, 8, 6, 0, 0, 0, 7, 7, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 8, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1737_valid : lpqSparseCertificateCheck lpqOrder10Cert1737 = true := by
  decide +kernel

theorem lpqOrder10Cert1737_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1737 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1737_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1737.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1737 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1737 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1737 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1737 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1737 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1737 lpqOrder10Cert1737_semantic_valid) s

theorem lpqOrder10Cert1737_real_primal_bound (x : Fin lpqOrder10Cert1737.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1737 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1737 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1737 lpqOrder10Cert1737_valid x h

def lpqOrder10Cert1738 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4545,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 4, 2, 1, 1, 3, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 2, 6, 6, 6, 1, 8, 8, 8, 9, 1, 2, 6, 6, 6, 6, 2, 7, 7, 9, 8, 2, 2, 2, 6, 6, 7, 3, 7, 9, 8, 3, 3, 3, 6, 6, 7, 7, 4, 9, 8, 4, 4, 2, 6, 6, 9, 9, 7, 5, 9, 2, 2, 5, 6, 6, 8, 8, 8, 9, 6, 2, 6, 6, 6, 6, 7, 7, 7, 9, 8, 7, 2, 2, 6, 6, 8, 8, 8, 9, 8, 2, 8, 2, 6, 6, 9, 9, 7, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1738_valid : lpqSparseCertificateCheck lpqOrder10Cert1738 = true := by
  decide +kernel

theorem lpqOrder10Cert1738_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1738 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1738_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1738.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1738 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1738 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1738 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1738 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1738 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1738 lpqOrder10Cert1738_semantic_valid) s

theorem lpqOrder10Cert1738_real_primal_bound (x : Fin lpqOrder10Cert1738.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1738 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1738 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1738 lpqOrder10Cert1738_valid x h

def lpqOrder10Cert1739 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4547,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 5, 3, 1, 4, 2, 2, 2, 0, 3, 3, 5, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 5, 5, 2, 2, 0, 4, 4, 1, 3, 3, 3, 3, 2, 2, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 4, 2, 0, 3, 1, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 8, 0, 2, 6, 6, 6, 1, 8, 8, 7, 8, 1, 2, 6, 6, 6, 6, 2, 7, 7, 8, 8, 2, 2, 2, 6, 6, 7, 3, 7, 8, 8, 3, 3, 3, 6, 6, 7, 7, 4, 8, 8, 4, 2, 2, 6, 6, 8, 8, 7, 5, 8, 2, 5, 5, 6, 6, 8, 8, 7, 8, 6, 2, 6, 6, 6, 6, 7, 7, 7, 8, 8, 7, 2, 2, 6, 6, 8, 8, 7, 8, 8, 2, 8, 2, 6, 6, 9, 9, 7, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1739_valid : lpqSparseCertificateCheck lpqOrder10Cert1739 = true := by
  decide +kernel

theorem lpqOrder10Cert1739_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1739 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1739_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1739.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1739 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1739 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1739 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1739 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1739 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1739 lpqOrder10Cert1739_semantic_valid) s

theorem lpqOrder10Cert1739_real_primal_bound (x : Fin lpqOrder10Cert1739.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1739 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1739 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1739 lpqOrder10Cert1739_valid x h

def lpqOrder10Cert1740 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4550,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 2, 3, 3, 2, 1, 1, 2, 1, 2, 2, 0, 3, 3, 4, 1, 1, 2, 3, 3, 3, 3, 0, 2, 3, 2, 2, 1, 2, 3, 3, 3, 2, 0, 3, 2, 2, 1, 2, 2, 2, 4, 3, 3, 0, 3, 3, 2, 1, 1, 1, 1, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 2, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 0, 1, 1, 1, 3, 2, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 6, 0, 6, 1, 6, 8, 8, 9, 1, 1, 6, 1, 6, 6, 2, 8, 8, 9, 2, 2, 6, 0, 6, 6, 6, 3, 8, 9, 8, 8, 3, 8, 6, 6, 6, 8, 4, 9, 8, 8, 4, 8, 9, 9, 6, 8, 8, 5, 0, 0, 9, 5, 6, 6, 6, 8, 8, 9, 6, 0, 6, 0, 7, 7, 7, 8, 8, 9, 0, 7, 7, 0, 6, 6, 6, 8, 8, 9, 8, 8, 8, 8, 9, 9, 6, 8, 8, 9, 0, 0, 9, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1740_valid : lpqSparseCertificateCheck lpqOrder10Cert1740 = true := by
  decide +kernel

theorem lpqOrder10Cert1740_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1740 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1740_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1740.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1740 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1740 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1740 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1740 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1740 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1740 lpqOrder10Cert1740_semantic_valid) s

theorem lpqOrder10Cert1740_real_primal_bound (x : Fin lpqOrder10Cert1740.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1740 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1740 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1740 lpqOrder10Cert1740_valid x h

def lpqOrder10Cert1741 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4555,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 1, 2, 4, 2, 4, 0, 2, 3, 3, 1, 3, 2, 4, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 8, 8, 1, 1, 0, 1, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 8, 8, 0, 3, 0, 3, 8, 6, 8, 7, 4, 8, 0, 0, 4, 2, 8, 6, 8, 7, 8, 5, 0, 0, 5, 2, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 8, 8, 1, 1, 2, 9],
  demands := [(1, 4), (1, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1741_valid : lpqSparseCertificateCheck lpqOrder10Cert1741 = true := by
  decide +kernel

theorem lpqOrder10Cert1741_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1741 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1741_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1741.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1741 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1741 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1741 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1741 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1741 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1741 lpqOrder10Cert1741_semantic_valid) s

theorem lpqOrder10Cert1741_real_primal_bound (x : Fin lpqOrder10Cert1741.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1741 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1741 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1741 lpqOrder10Cert1741_valid x h

def lpqOrder10Cert1742 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4556,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 1, 2, 2, 2, 4, 0, 2, 3, 3, 1, 3, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 8, 8, 0, 3, 0, 3, 8, 8, 8, 7, 4, 8, 0, 0, 4, 0, 8, 8, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1742_valid : lpqSparseCertificateCheck lpqOrder10Cert1742 = true := by
  decide +kernel

theorem lpqOrder10Cert1742_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1742 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1742_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1742.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1742 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1742 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1742 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1742 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1742 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1742 lpqOrder10Cert1742_semantic_valid) s

theorem lpqOrder10Cert1742_real_primal_bound (x : Fin lpqOrder10Cert1742.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1742 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1742 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1742 lpqOrder10Cert1742_valid x h

def lpqOrder10Cert1743 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4557,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 3, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 8, 8, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 2, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 8, 8, 1, 1, 2, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1743_valid : lpqSparseCertificateCheck lpqOrder10Cert1743 = true := by
  decide +kernel

theorem lpqOrder10Cert1743_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1743 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1743_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1743.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1743 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1743 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1743 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1743 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1743 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1743 lpqOrder10Cert1743_semantic_valid) s

theorem lpqOrder10Cert1743_real_primal_bound (x : Fin lpqOrder10Cert1743.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1743 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1743 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1743 lpqOrder10Cert1743_valid x h

def lpqOrder10Cert1744 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4558,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 0, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1744_valid : lpqSparseCertificateCheck lpqOrder10Cert1744 = true := by
  decide +kernel

theorem lpqOrder10Cert1744_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1744 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1744_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1744.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1744 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1744 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1744 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1744 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1744 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1744 lpqOrder10Cert1744_semantic_valid) s

theorem lpqOrder10Cert1744_real_primal_bound (x : Fin lpqOrder10Cert1744.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1744 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1744 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1744 lpqOrder10Cert1744_valid x h

def lpqOrder10Cert1745 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4559,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 8, 0, 2, 6, 6, 6, 1, 8, 8, 9, 8, 1, 2, 6, 6, 6, 6, 2, 7, 7, 8, 8, 2, 2, 2, 6, 6, 7, 3, 7, 8, 8, 3, 3, 2, 6, 6, 7, 7, 4, 9, 9, 4, 2, 4, 6, 6, 8, 8, 9, 5, 8, 2, 5, 5, 6, 6, 8, 8, 9, 8, 6, 2, 6, 6, 6, 6, 7, 7, 7, 8, 8, 7, 2, 2, 6, 6, 8, 8, 7, 8, 8, 2, 8, 2, 6, 6, 9, 7, 9, 9, 9, 2, 2, 9],
  demands := [(0, 7), (1, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1745_valid : lpqSparseCertificateCheck lpqOrder10Cert1745 = true := by
  decide +kernel

theorem lpqOrder10Cert1745_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1745 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1745_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1745.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1745 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1745 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1745 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1745 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1745 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1745 lpqOrder10Cert1745_semantic_valid) s

theorem lpqOrder10Cert1745_real_primal_bound (x : Fin lpqOrder10Cert1745.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1745 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1745 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1745 lpqOrder10Cert1745_valid x h

def lpqOrder10Cert1746 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4561,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 2, 1, 2, 0, 2, 2, 3, 3, 1, 1, 2, 3, 2, 2, 0, 2, 3, 3, 1, 3, 2, 1, 2, 2, 2, 0, 3, 3, 3, 1, 2, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 2, 3, 3, 3, 3, 2, 0, 2, 2, 1, 2, 1, 1, 1, 3, 2, 2, 0, 2, 1, 2, 1, 1, 3, 1, 2, 2, 2, 0, 1, 2, 2, 2, 2, 2, 1, 1, 1, 1, 0, 1, 1, 3, 1, 1, 2, 2, 2, 2, 1, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 6, 0, 6, 1, 6, 7, 8, 8, 1, 1, 6, 0, 6, 6, 2, 9, 8, 8, 2, 0, 6, 2, 7, 7, 9, 3, 8, 8, 0, 3, 7, 3, 6, 6, 6, 7, 4, 8, 8, 8, 4, 8, 6, 6, 6, 7, 8, 5, 8, 8, 5, 8, 6, 6, 6, 7, 8, 8, 6, 0, 6, 0, 7, 7, 6, 7, 8, 8, 0, 7, 7, 0, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 6, 9, 9, 8, 8, 0, 0, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1746_valid : lpqSparseCertificateCheck lpqOrder10Cert1746 = true := by
  decide +kernel

theorem lpqOrder10Cert1746_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1746 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1746_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1746.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1746 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1746 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1746 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1746 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1746 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1746 lpqOrder10Cert1746_semantic_valid) s

theorem lpqOrder10Cert1746_real_primal_bound (x : Fin lpqOrder10Cert1746.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1746 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1746 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1746 lpqOrder10Cert1746_valid x h

def lpqOrder10Cert1747 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4564,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 1, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 7, 8, 3, 9, 9, 0, 3, 3, 0, 9, 9, 9, 7, 4, 9, 0, 0, 0, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 6, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1747_valid : lpqSparseCertificateCheck lpqOrder10Cert1747 = true := by
  decide +kernel

theorem lpqOrder10Cert1747_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1747 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1747_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1747.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1747 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1747 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1747 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1747 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1747 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1747 lpqOrder10Cert1747_semantic_valid) s

theorem lpqOrder10Cert1747_real_primal_bound (x : Fin lpqOrder10Cert1747.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1747 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1747 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1747 lpqOrder10Cert1747_valid x h

def lpqOrder10Cert1748 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4565,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 0, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 7, 8, 3, 9, 9, 0, 3, 3, 3, 9, 6, 9, 9, 4, 9, 0, 0, 0, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 6, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1748_valid : lpqSparseCertificateCheck lpqOrder10Cert1748 = true := by
  decide +kernel

theorem lpqOrder10Cert1748_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1748 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1748_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1748.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1748 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1748 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1748 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1748 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1748 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1748 lpqOrder10Cert1748_semantic_valid) s

theorem lpqOrder10Cert1748_real_primal_bound (x : Fin lpqOrder10Cert1748.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1748 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1748 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1748 lpqOrder10Cert1748_valid x h

def lpqOrder10Cert1749 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4566,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 1, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 7, 8, 3, 9, 9, 0, 3, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 6, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1749_valid : lpqSparseCertificateCheck lpqOrder10Cert1749 = true := by
  decide +kernel

theorem lpqOrder10Cert1749_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1749 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1749_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1749.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1749 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1749 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1749 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1749 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1749 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1749 lpqOrder10Cert1749_semantic_valid) s

theorem lpqOrder10Cert1749_real_primal_bound (x : Fin lpqOrder10Cert1749.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1749 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1749 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1749 lpqOrder10Cert1749_valid x h

def lpqOrder10Cert1750 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4567,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (5, 8), (5, 9), (6, 7), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 4, 2, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 3, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 1, 2, 2, 1, 1, 1, 3, 1, 0, 2, 2, 4, 4, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 9, 0, 6, 2, 6, 6, 1, 7, 7, 7, 9, 1, 6, 2, 6, 6, 6, 2, 7, 7, 8, 7, 2, 2, 2, 6, 6, 7, 3, 7, 8, 7, 3, 3, 3, 6, 6, 7, 7, 4, 8, 7, 4, 4, 2, 6, 6, 8, 8, 8, 5, 9, 2, 5, 5, 6, 6, 7, 7, 7, 9, 6, 6, 2, 6, 6, 6, 7, 7, 7, 8, 7, 7, 2, 2, 6, 6, 8, 8, 8, 8, 7, 2, 8, 2, 6, 6, 9, 9, 7, 9, 9, 2, 2, 9],
  demands := [(0, 8), (1, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1750_valid : lpqSparseCertificateCheck lpqOrder10Cert1750 = true := by
  decide +kernel

theorem lpqOrder10Cert1750_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1750 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1750_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1750.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1750 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1750 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1750 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1750 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1750 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1750 lpqOrder10Cert1750_semantic_valid) s

theorem lpqOrder10Cert1750_real_primal_bound (x : Fin lpqOrder10Cert1750.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1750 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1750 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1750 lpqOrder10Cert1750_valid x h

def lpqOrder10Cert1751 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4571,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 4, 1, 3, 1, 3, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 0, 2, 0, 7, 7, 6, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 6, 7, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 6, 7, 8, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (20, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1751_valid : lpqSparseCertificateCheck lpqOrder10Cert1751 = true := by
  decide +kernel

theorem lpqOrder10Cert1751_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1751 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1751_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1751.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1751 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1751 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1751 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1751 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1751 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1751 lpqOrder10Cert1751_semantic_valid) s

theorem lpqOrder10Cert1751_real_primal_bound (x : Fin lpqOrder10Cert1751.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1751 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1751 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1751 lpqOrder10Cert1751_valid x h

def lpqOrder10Cert1752 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4572,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 6, 7, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 7, 8, 9, 0, 0, 0, 9],
  demands := [(1, 4), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1752_valid : lpqSparseCertificateCheck lpqOrder10Cert1752 = true := by
  decide +kernel

theorem lpqOrder10Cert1752_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1752 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1752_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1752.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1752 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1752 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1752 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1752 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1752 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1752 lpqOrder10Cert1752_semantic_valid) s

theorem lpqOrder10Cert1752_real_primal_bound (x : Fin lpqOrder10Cert1752.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1752 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1752 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1752 lpqOrder10Cert1752_valid x h

def lpqOrder10Cert1753 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4573,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 6, 7, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 7, 8, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1753_valid : lpqSparseCertificateCheck lpqOrder10Cert1753 = true := by
  decide +kernel

theorem lpqOrder10Cert1753_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1753 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1753_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1753.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1753 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1753 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1753 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1753 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1753 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1753 lpqOrder10Cert1753_semantic_valid) s

theorem lpqOrder10Cert1753_real_primal_bound (x : Fin lpqOrder10Cert1753.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1753 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1753 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1753 lpqOrder10Cert1753_valid x h

def lpqOrder10Cert1754 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4574,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 8, 0, 0, 2, 0, 6, 1, 6, 7, 9, 8, 1, 1, 2, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 0, 7, 7, 8, 3, 8, 8, 0, 3, 3, 0, 9, 9, 8, 8, 4, 8, 2, 3, 4, 4, 6, 6, 8, 8, 8, 5, 2, 3, 5, 4, 6, 6, 6, 7, 9, 8, 6, 0, 2, 0, 7, 7, 6, 7, 9, 8, 0, 7, 3, 0, 6, 6, 8, 8, 8, 8, 2, 3, 8, 4, 9, 9, 6, 7, 9, 8, 0, 0, 4, 9],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1754_valid : lpqSparseCertificateCheck lpqOrder10Cert1754 = true := by
  decide +kernel

theorem lpqOrder10Cert1754_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1754 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1754_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1754.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1754 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1754 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1754 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1754 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1754 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1754 lpqOrder10Cert1754_semantic_valid) s

theorem lpqOrder10Cert1754_real_primal_bound (x : Fin lpqOrder10Cert1754.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1754 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1754 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1754 lpqOrder10Cert1754_valid x h

def lpqOrder10Cert1755 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4575,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 9, 8, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 0, 7, 7, 8, 3, 8, 8, 0, 3, 3, 0, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 7, 9, 8, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1755_valid : lpqSparseCertificateCheck lpqOrder10Cert1755 = true := by
  decide +kernel

theorem lpqOrder10Cert1755_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1755 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1755_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1755.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1755 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1755 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1755 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1755 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1755 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1755 lpqOrder10Cert1755_semantic_valid) s

theorem lpqOrder10Cert1755_real_primal_bound (x : Fin lpqOrder10Cert1755.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1755 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1755 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1755 lpqOrder10Cert1755_valid x h

def lpqOrder10Cert1756 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4576,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 0, 7, 7, 8, 3, 8, 8, 0, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 7, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1756_valid : lpqSparseCertificateCheck lpqOrder10Cert1756 = true := by
  decide +kernel

theorem lpqOrder10Cert1756_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1756 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1756_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1756.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1756 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1756 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1756 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1756 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1756 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1756 lpqOrder10Cert1756_semantic_valid) s

theorem lpqOrder10Cert1756_real_primal_bound (x : Fin lpqOrder10Cert1756.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1756 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1756 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1756 lpqOrder10Cert1756_valid x h

def lpqOrder10Cert1757 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4579,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 2, 7, 7, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 7, 8, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1757_valid : lpqSparseCertificateCheck lpqOrder10Cert1757 = true := by
  decide +kernel

theorem lpqOrder10Cert1757_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1757 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1757_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1757.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1757 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1757 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1757 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1757 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1757 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1757 lpqOrder10Cert1757_semantic_valid) s

theorem lpqOrder10Cert1757_real_primal_bound (x : Fin lpqOrder10Cert1757.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1757 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1757 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1757 lpqOrder10Cert1757_valid x h

def lpqOrder10Cert1758 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4584,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 0, 2, 2, 7, 7, 6, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 6, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1758_valid : lpqSparseCertificateCheck lpqOrder10Cert1758 = true := by
  decide +kernel

theorem lpqOrder10Cert1758_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1758 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1758_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1758.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1758 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1758 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1758 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1758 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1758 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1758 lpqOrder10Cert1758_semantic_valid) s

theorem lpqOrder10Cert1758_real_primal_bound (x : Fin lpqOrder10Cert1758.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1758 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1758 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1758 lpqOrder10Cert1758_valid x h

def lpqOrder10Cert1759 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4585,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 4, 1, 3, 1, 3, 2, 2, 4, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 0, 2, 0, 7, 7, 6, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 6, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1759_valid : lpqSparseCertificateCheck lpqOrder10Cert1759 = true := by
  decide +kernel

theorem lpqOrder10Cert1759_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1759 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1759_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1759.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1759 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1759 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1759 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1759 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1759 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1759 lpqOrder10Cert1759_semantic_valid) s

theorem lpqOrder10Cert1759_real_primal_bound (x : Fin lpqOrder10Cert1759.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1759 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1759 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1759 lpqOrder10Cert1759_valid x h

def lpqOrder10Cert1760 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4586,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 0, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1760_valid : lpqSparseCertificateCheck lpqOrder10Cert1760 = true := by
  decide +kernel

theorem lpqOrder10Cert1760_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1760 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1760_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1760.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1760 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1760 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1760 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1760 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1760 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1760 lpqOrder10Cert1760_semantic_valid) s

theorem lpqOrder10Cert1760_real_primal_bound (x : Fin lpqOrder10Cert1760.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1760 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1760 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1760 lpqOrder10Cert1760_valid x h

def lpqOrder10Cert1761 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4587,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 1, 6, 1, 6, 7, 8, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 1, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 6, 9, 9, 7, 8, 5, 1, 1, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 1, 7, 7, 6, 7, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 7, 8, 9, 1, 1, 2, 9],
  demands := [(0, 5), (1, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1761_valid : lpqSparseCertificateCheck lpqOrder10Cert1761 = true := by
  decide +kernel

theorem lpqOrder10Cert1761_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1761 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1761_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1761.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1761 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1761 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1761 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1761 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1761 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1761 lpqOrder10Cert1761_semantic_valid) s

theorem lpqOrder10Cert1761_real_primal_bound (x : Fin lpqOrder10Cert1761.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1761 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1761 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1761 lpqOrder10Cert1761_valid x h

def lpqOrder10Cert1762 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4588,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 7, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1762_valid : lpqSparseCertificateCheck lpqOrder10Cert1762 = true := by
  decide +kernel

theorem lpqOrder10Cert1762_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1762 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1762_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1762.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1762 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1762 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1762 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1762 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1762 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1762 lpqOrder10Cert1762_semantic_valid) s

theorem lpqOrder10Cert1762_real_primal_bound (x : Fin lpqOrder10Cert1762.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1762 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1762 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1762 lpqOrder10Cert1762_valid x h

def lpqOrder10Cert1763 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4589,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 4, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 0, 0, 6, 6, 2, 7, 8, 8, 2, 0, 2, 0, 7, 7, 6, 3, 9, 8, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 3), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1763_valid : lpqSparseCertificateCheck lpqOrder10Cert1763 = true := by
  decide +kernel

theorem lpqOrder10Cert1763_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1763 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1763_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1763.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1763 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1763 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1763 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1763 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1763 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1763 lpqOrder10Cert1763_semantic_valid) s

theorem lpqOrder10Cert1763_real_primal_bound (x : Fin lpqOrder10Cert1763.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1763 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1763 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1763 lpqOrder10Cert1763_valid x h

def lpqOrder10Cert1764 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4590,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 9, 8, 1, 1, 0, 1, 6, 6, 2, 7, 8, 8, 2, 0, 2, 1, 7, 7, 6, 3, 9, 8, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 4, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 7, 8, 8, 0, 0, 8, 4, 6, 9, 6, 9, 9, 8, 1, 1, 4, 9],
  demands := [(1, 5), (2, 3), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1764_valid : lpqSparseCertificateCheck lpqOrder10Cert1764 = true := by
  decide +kernel

theorem lpqOrder10Cert1764_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1764 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1764_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1764.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1764 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1764 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1764 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1764 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1764 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1764 lpqOrder10Cert1764_semantic_valid) s

theorem lpqOrder10Cert1764_real_primal_bound (x : Fin lpqOrder10Cert1764.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1764 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1764 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1764 lpqOrder10Cert1764_valid x h

def lpqOrder10Cert1765 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4591,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 4, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 0, 2, 0, 7, 7, 6, 3, 9, 8, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 8, 0, 0, 0, 9],
  demands := [(2, 3), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1765_valid : lpqSparseCertificateCheck lpqOrder10Cert1765 = true := by
  decide +kernel

theorem lpqOrder10Cert1765_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1765 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1765_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1765.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1765 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1765 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1765 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1765 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1765 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1765 lpqOrder10Cert1765_semantic_valid) s

theorem lpqOrder10Cert1765_real_primal_bound (x : Fin lpqOrder10Cert1765.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1765 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1765 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1765 lpqOrder10Cert1765_valid x h

def lpqOrder10Cert1766 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4592,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 9, 8, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 1, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 2, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 7, 9, 8, 1, 1, 2, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1766_valid : lpqSparseCertificateCheck lpqOrder10Cert1766 = true := by
  decide +kernel

theorem lpqOrder10Cert1766_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1766 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1766_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1766.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1766 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1766 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1766 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1766 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1766 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1766 lpqOrder10Cert1766_semantic_valid) s

theorem lpqOrder10Cert1766_real_primal_bound (x : Fin lpqOrder10Cert1766.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1766 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1766 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1766 lpqOrder10Cert1766_valid x h

def lpqOrder10Cert1767 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4593,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1767_valid : lpqSparseCertificateCheck lpqOrder10Cert1767 = true := by
  decide +kernel

theorem lpqOrder10Cert1767_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1767 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1767_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1767.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1767 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1767 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1767 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1767 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1767 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1767 lpqOrder10Cert1767_semantic_valid) s

theorem lpqOrder10Cert1767_real_primal_bound (x : Fin lpqOrder10Cert1767.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1767 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1767 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1767 lpqOrder10Cert1767_valid x h

def lpqOrder10Cert1768 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4597,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 3, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 9, 0, 0, 0, 0, 7, 1, 7, 7, 8, 9, 0, 1, 1, 1, 7, 7, 2, 7, 8, 9, 0, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 7, 9, 8, 5, 0, 0, 0, 5, 6, 7, 7, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1768_valid : lpqSparseCertificateCheck lpqOrder10Cert1768 = true := by
  decide +kernel

theorem lpqOrder10Cert1768_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1768 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1768_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1768.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1768 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1768 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1768 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1768 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1768 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1768 lpqOrder10Cert1768_semantic_valid) s

theorem lpqOrder10Cert1768_real_primal_bound (x : Fin lpqOrder10Cert1768.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1768 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1768 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1768 lpqOrder10Cert1768_valid x h

def lpqOrder10Cert1769 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4600,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 2, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 9, 8, 9, 2, 0, 2, 2, 7, 7, 9, 3, 8, 9, 0, 3, 0, 3, 8, 8, 8, 7, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(3, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1769_valid : lpqSparseCertificateCheck lpqOrder10Cert1769 = true := by
  decide +kernel

theorem lpqOrder10Cert1769_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1769 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1769_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1769.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1769 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1769 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1769 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1769 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1769 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1769 lpqOrder10Cert1769_semantic_valid) s

theorem lpqOrder10Cert1769_real_primal_bound (x : Fin lpqOrder10Cert1769.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1769 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1769 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1769 lpqOrder10Cert1769_valid x h

def lpqOrder10Cert1770 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4601,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 0, 2, 2, 7, 7, 6, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1770_valid : lpqSparseCertificateCheck lpqOrder10Cert1770 = true := by
  decide +kernel

theorem lpqOrder10Cert1770_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1770 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1770_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1770.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1770 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1770 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1770 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1770 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1770 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1770 lpqOrder10Cert1770_semantic_valid) s

theorem lpqOrder10Cert1770_real_primal_bound (x : Fin lpqOrder10Cert1770.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1770 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1770 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1770 lpqOrder10Cert1770_valid x h

def lpqOrder10Cert1771 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4602,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 4, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 7, 8, 9, 2, 0, 2, 0, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1771_valid : lpqSparseCertificateCheck lpqOrder10Cert1771 = true := by
  decide +kernel

theorem lpqOrder10Cert1771_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1771 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1771_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1771.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1771 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1771 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1771 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1771 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1771 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1771 lpqOrder10Cert1771_semantic_valid) s

theorem lpqOrder10Cert1771_real_primal_bound (x : Fin lpqOrder10Cert1771.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1771 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1771 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1771 lpqOrder10Cert1771_valid x h

def lpqOrder10Cert1772 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4603,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 1, 2, 6, 6, 2, 9, 8, 9, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 6, 6, 9, 9, 9, 5, 2, 3, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 7, 8, 9, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1772_valid : lpqSparseCertificateCheck lpqOrder10Cert1772 = true := by
  decide +kernel

theorem lpqOrder10Cert1772_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1772 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1772_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1772.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1772 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1772 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1772 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1772 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1772 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1772 lpqOrder10Cert1772_semantic_valid) s

theorem lpqOrder10Cert1772_real_primal_bound (x : Fin lpqOrder10Cert1772.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1772 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1772 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1772 lpqOrder10Cert1772_valid x h

def lpqOrder10Cert1773 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4604,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 9, 8, 9, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1773_valid : lpqSparseCertificateCheck lpqOrder10Cert1773 = true := by
  decide +kernel

theorem lpqOrder10Cert1773_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1773 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1773_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1773.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1773 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1773 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1773 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1773 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1773 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1773 lpqOrder10Cert1773_semantic_valid) s

theorem lpqOrder10Cert1773_real_primal_bound (x : Fin lpqOrder10Cert1773.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1773 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1773 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1773 lpqOrder10Cert1773_valid x h

def lpqOrder10Cert1774 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4605,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 9, 8, 9, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1774_valid : lpqSparseCertificateCheck lpqOrder10Cert1774 = true := by
  decide +kernel

theorem lpqOrder10Cert1774_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1774 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1774_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1774.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1774 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1774 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1774 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1774 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1774 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1774 lpqOrder10Cert1774_semantic_valid) s

theorem lpqOrder10Cert1774_real_primal_bound (x : Fin lpqOrder10Cert1774.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1774 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1774 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1774 lpqOrder10Cert1774_valid x h

def lpqOrder10Cert1775 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4609,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 1, 6, 1, 6, 7, 8, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 2, 6, 9, 9, 9, 8, 5, 1, 1, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 1, 7, 7, 6, 7, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 8, 9, 1, 1, 2, 9],
  demands := [(0, 5), (1, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1775_valid : lpqSparseCertificateCheck lpqOrder10Cert1775 = true := by
  decide +kernel

theorem lpqOrder10Cert1775_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1775 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1775_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1775.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1775 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1775 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1775 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1775 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1775 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1775 lpqOrder10Cert1775_semantic_valid) s

theorem lpqOrder10Cert1775_real_primal_bound (x : Fin lpqOrder10Cert1775.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1775 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1775 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1775 lpqOrder10Cert1775_valid x h

end Erdos23
