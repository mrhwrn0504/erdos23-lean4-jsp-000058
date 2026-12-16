module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1776 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4610,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 4), (4, 5)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1776_valid : lpqSparseCertificateCheck lpqOrder10Cert1776 = true := by
  decide +kernel

theorem lpqOrder10Cert1776_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1776 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1776_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1776.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1776 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1776 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1776 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1776 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1776 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1776 lpqOrder10Cert1776_semantic_valid) s

theorem lpqOrder10Cert1776_real_primal_bound (x : Fin lpqOrder10Cert1776.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1776 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1776 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1776 lpqOrder10Cert1776_valid x h

def lpqOrder10Cert1777 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4611,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1777_valid : lpqSparseCertificateCheck lpqOrder10Cert1777 = true := by
  decide +kernel

theorem lpqOrder10Cert1777_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1777 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1777_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1777.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1777 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1777 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1777 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1777 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1777 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1777 lpqOrder10Cert1777_semantic_valid) s

theorem lpqOrder10Cert1777_real_primal_bound (x : Fin lpqOrder10Cert1777.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1777 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1777 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1777 lpqOrder10Cert1777_valid x h

def lpqOrder10Cert1778 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4612,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 0, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1778_valid : lpqSparseCertificateCheck lpqOrder10Cert1778 = true := by
  decide +kernel

theorem lpqOrder10Cert1778_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1778 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1778_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1778.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1778 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1778 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1778 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1778 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1778 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1778 lpqOrder10Cert1778_semantic_valid) s

theorem lpqOrder10Cert1778_real_primal_bound (x : Fin lpqOrder10Cert1778.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1778 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1778 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1778 lpqOrder10Cert1778_valid x h

def lpqOrder10Cert1779 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4613,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 9, 9, 5, 1, 1, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 1, 7, 7, 6, 7, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [(0, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1779_valid : lpqSparseCertificateCheck lpqOrder10Cert1779 = true := by
  decide +kernel

theorem lpqOrder10Cert1779_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1779 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1779_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1779.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1779 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1779 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1779 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1779 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1779 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1779 lpqOrder10Cert1779_semantic_valid) s

theorem lpqOrder10Cert1779_real_primal_bound (x : Fin lpqOrder10Cert1779.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1779 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1779 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1779 lpqOrder10Cert1779_valid x h

def lpqOrder10Cert1780 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4614,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1780_valid : lpqSparseCertificateCheck lpqOrder10Cert1780 = true := by
  decide +kernel

theorem lpqOrder10Cert1780_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1780 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1780_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1780.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1780 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1780 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1780 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1780 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1780 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1780 lpqOrder10Cert1780_semantic_valid) s

theorem lpqOrder10Cert1780_real_primal_bound (x : Fin lpqOrder10Cert1780.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1780 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1780 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1780 lpqOrder10Cert1780_valid x h

def lpqOrder10Cert1781 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4617,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 9, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1781_valid : lpqSparseCertificateCheck lpqOrder10Cert1781 = true := by
  decide +kernel

theorem lpqOrder10Cert1781_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1781 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1781_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1781.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1781 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1781 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1781 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1781 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1781 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1781 lpqOrder10Cert1781_semantic_valid) s

theorem lpqOrder10Cert1781_real_primal_bound (x : Fin lpqOrder10Cert1781.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1781 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1781 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1781 lpqOrder10Cert1781_valid x h

def lpqOrder10Cert1782 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4618,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1782_valid : lpqSparseCertificateCheck lpqOrder10Cert1782 = true := by
  decide +kernel

theorem lpqOrder10Cert1782_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1782 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1782_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1782.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1782 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1782 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1782 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1782 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1782 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1782 lpqOrder10Cert1782_semantic_valid) s

theorem lpqOrder10Cert1782_real_primal_bound (x : Fin lpqOrder10Cert1782.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1782 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1782 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1782 lpqOrder10Cert1782_valid x h

def lpqOrder10Cert1783 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4619,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 1, 7, 7, 8, 3, 8, 9, 0, 3, 3, 1, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 6, 7, 9, 5, 1, 1, 4, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 1, 7, 7, 6, 7, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 4, 6, 9, 6, 7, 9, 9, 1, 1, 4, 9],
  demands := [(0, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1783_valid : lpqSparseCertificateCheck lpqOrder10Cert1783 = true := by
  decide +kernel

theorem lpqOrder10Cert1783_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1783 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1783_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1783.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1783 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1783 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1783 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1783 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1783 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1783 lpqOrder10Cert1783_semantic_valid) s

theorem lpqOrder10Cert1783_real_primal_bound (x : Fin lpqOrder10Cert1783.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1783 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1783 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1783 lpqOrder10Cert1783_valid x h

def lpqOrder10Cert1784 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4620,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1784_valid : lpqSparseCertificateCheck lpqOrder10Cert1784 = true := by
  decide +kernel

theorem lpqOrder10Cert1784_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1784 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1784_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1784.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1784 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1784 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1784 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1784 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1784 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1784 lpqOrder10Cert1784_semantic_valid) s

theorem lpqOrder10Cert1784_real_primal_bound (x : Fin lpqOrder10Cert1784.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1784 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1784 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1784 lpqOrder10Cert1784_valid x h

def lpqOrder10Cert1785 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4621,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 7, 8, 8, 2, 0, 2, 1, 7, 7, 6, 3, 8, 8, 0, 3, 0, 1, 8, 9, 8, 7, 4, 8, 0, 0, 4, 4, 8, 9, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 7, 8, 8, 0, 0, 8, 4, 6, 9, 6, 7, 9, 9, 1, 1, 4, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1785_valid : lpqSparseCertificateCheck lpqOrder10Cert1785 = true := by
  decide +kernel

theorem lpqOrder10Cert1785_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1785 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1785_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1785.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1785 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1785 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1785 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1785 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1785 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1785 lpqOrder10Cert1785_semantic_valid) s

theorem lpqOrder10Cert1785_real_primal_bound (x : Fin lpqOrder10Cert1785.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1785 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1785 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1785 lpqOrder10Cert1785_valid x h

def lpqOrder10Cert1786 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4622,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 0, 2, 0, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1786_valid : lpqSparseCertificateCheck lpqOrder10Cert1786 = true := by
  decide +kernel

theorem lpqOrder10Cert1786_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1786 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1786_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1786.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1786 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1786 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1786 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1786 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1786 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1786 lpqOrder10Cert1786_semantic_valid) s

theorem lpqOrder10Cert1786_real_primal_bound (x : Fin lpqOrder10Cert1786.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1786 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1786 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1786 lpqOrder10Cert1786_valid x h

def lpqOrder10Cert1787 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4623,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 2, 0, 6, 1, 6, 7, 9, 9, 1, 1, 2, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 0, 7, 7, 8, 3, 8, 8, 0, 3, 3, 0, 9, 6, 8, 8, 4, 8, 2, 3, 4, 4, 9, 6, 8, 8, 8, 5, 2, 3, 5, 5, 6, 6, 6, 7, 9, 9, 6, 0, 2, 0, 7, 7, 6, 7, 9, 9, 0, 7, 3, 0, 6, 6, 8, 8, 8, 8, 2, 3, 8, 4, 9, 6, 6, 7, 9, 9, 0, 0, 4, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1787_valid : lpqSparseCertificateCheck lpqOrder10Cert1787 = true := by
  decide +kernel

theorem lpqOrder10Cert1787_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1787 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1787_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1787.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1787 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1787 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1787 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1787 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1787 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1787 lpqOrder10Cert1787_semantic_valid) s

theorem lpqOrder10Cert1787_real_primal_bound (x : Fin lpqOrder10Cert1787.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1787 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1787 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1787 lpqOrder10Cert1787_valid x h

def lpqOrder10Cert1788 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4624,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 0, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 0, 7, 7, 8, 3, 8, 8, 0, 3, 3, 0, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1788_valid : lpqSparseCertificateCheck lpqOrder10Cert1788 = true := by
  decide +kernel

theorem lpqOrder10Cert1788_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1788 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1788_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1788.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1788 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1788 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1788 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1788 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1788 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1788 lpqOrder10Cert1788_semantic_valid) s

theorem lpqOrder10Cert1788_real_primal_bound (x : Fin lpqOrder10Cert1788.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1788 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1788 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1788 lpqOrder10Cert1788_valid x h

def lpqOrder10Cert1789 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4625,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 1, 7, 7, 8, 3, 8, 8, 0, 3, 3, 1, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 4, 6, 9, 6, 7, 9, 9, 1, 1, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1789_valid : lpqSparseCertificateCheck lpqOrder10Cert1789 = true := by
  decide +kernel

theorem lpqOrder10Cert1789_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1789 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1789_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1789.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1789 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1789 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1789 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1789 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1789 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1789 lpqOrder10Cert1789_semantic_valid) s

theorem lpqOrder10Cert1789_real_primal_bound (x : Fin lpqOrder10Cert1789.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1789 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1789 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1789 lpqOrder10Cert1789_valid x h

def lpqOrder10Cert1790 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4626,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 0, 7, 7, 8, 3, 8, 8, 0, 3, 3, 0, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1790_valid : lpqSparseCertificateCheck lpqOrder10Cert1790 = true := by
  decide +kernel

theorem lpqOrder10Cert1790_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1790 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1790_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1790.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1790 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1790 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1790 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1790 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1790 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1790 lpqOrder10Cert1790_semantic_valid) s

theorem lpqOrder10Cert1790_real_primal_bound (x : Fin lpqOrder10Cert1790.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1790 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1790 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1790 lpqOrder10Cert1790_valid x h

def lpqOrder10Cert1791 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4630,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 1, 1, 6, 6, 2, 8, 9, 9, 2, 0, 2, 0, 7, 7, 8, 3, 9, 9, 0, 3, 3, 0, 9, 9, 6, 7, 4, 9, 0, 0, 0, 4, 9, 9, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 0, 7, 7, 6, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1791_valid : lpqSparseCertificateCheck lpqOrder10Cert1791 = true := by
  decide +kernel

theorem lpqOrder10Cert1791_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1791 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1791_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1791.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1791 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1791 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1791 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1791 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1791 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1791 lpqOrder10Cert1791_semantic_valid) s

theorem lpqOrder10Cert1791_real_primal_bound (x : Fin lpqOrder10Cert1791.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1791 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1791 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1791 lpqOrder10Cert1791_valid x h

def lpqOrder10Cert1792 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4631,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1792_valid : lpqSparseCertificateCheck lpqOrder10Cert1792 = true := by
  decide +kernel

theorem lpqOrder10Cert1792_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1792 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1792_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1792.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1792 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1792 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1792 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1792 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1792 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1792 lpqOrder10Cert1792_semantic_valid) s

theorem lpqOrder10Cert1792_real_primal_bound (x : Fin lpqOrder10Cert1792.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1792 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1792 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1792 lpqOrder10Cert1792_valid x h

def lpqOrder10Cert1793 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4632,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 9, 9, 2, 0, 0, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 8, 9, 7, 4, 8, 0, 0, 4, 4, 8, 8, 9, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1793_valid : lpqSparseCertificateCheck lpqOrder10Cert1793 = true := by
  decide +kernel

theorem lpqOrder10Cert1793_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1793 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1793_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1793.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1793 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1793 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1793 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1793 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1793 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1793 lpqOrder10Cert1793_semantic_valid) s

theorem lpqOrder10Cert1793_real_primal_bound (x : Fin lpqOrder10Cert1793.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1793 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1793 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1793 lpqOrder10Cert1793_valid x h

def lpqOrder10Cert1794 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4633,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 8, 6, 7, 8, 8, 0, 0, 8, 4, 6, 6, 9, 9, 9, 9, 2, 3, 4, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1794_valid : lpqSparseCertificateCheck lpqOrder10Cert1794 = true := by
  decide +kernel

theorem lpqOrder10Cert1794_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1794 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1794_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1794.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1794 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1794 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1794 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1794 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1794 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1794 lpqOrder10Cert1794_semantic_valid) s

theorem lpqOrder10Cert1794_real_primal_bound (x : Fin lpqOrder10Cert1794.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1794 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1794 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1794 lpqOrder10Cert1794_valid x h

def lpqOrder10Cert1795 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4634,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1795_valid : lpqSparseCertificateCheck lpqOrder10Cert1795 = true := by
  decide +kernel

theorem lpqOrder10Cert1795_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1795 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1795_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1795.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1795 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1795 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1795 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1795 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1795 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1795 lpqOrder10Cert1795_semantic_valid) s

theorem lpqOrder10Cert1795_real_primal_bound (x : Fin lpqOrder10Cert1795.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1795 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1795 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1795 lpqOrder10Cert1795_valid x h

def lpqOrder10Cert1796 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4635,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 9, 9, 9, 2, 0, 0, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 9, 9, 4, 8, 0, 0, 4, 4, 8, 8, 9, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1796_valid : lpqSparseCertificateCheck lpqOrder10Cert1796 = true := by
  decide +kernel

theorem lpqOrder10Cert1796_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1796 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1796_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1796.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1796 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1796 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1796 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1796 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1796 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1796 lpqOrder10Cert1796_semantic_valid) s

theorem lpqOrder10Cert1796_real_primal_bound (x : Fin lpqOrder10Cert1796.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1796 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1796 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1796 lpqOrder10Cert1796_valid x h

def lpqOrder10Cert1797 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4637,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 1, 8, 9, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 9, 7, 9, 5, 1, 1, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 1, 7, 7, 6, 7, 8, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 9, 9, 7, 9, 9, 1, 1, 2, 9],
  demands := [(0, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1797_valid : lpqSparseCertificateCheck lpqOrder10Cert1797 = true := by
  decide +kernel

theorem lpqOrder10Cert1797_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1797 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1797_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1797.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1797 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1797 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1797 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1797 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1797 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1797 lpqOrder10Cert1797_semantic_valid) s

theorem lpqOrder10Cert1797_real_primal_bound (x : Fin lpqOrder10Cert1797.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1797 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1797 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1797 lpqOrder10Cert1797_valid x h

def lpqOrder10Cert1798 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4638,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1798_valid : lpqSparseCertificateCheck lpqOrder10Cert1798 = true := by
  decide +kernel

theorem lpqOrder10Cert1798_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1798 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1798_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1798.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1798 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1798 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1798 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1798 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1798 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1798 lpqOrder10Cert1798_semantic_valid) s

theorem lpqOrder10Cert1798_real_primal_bound (x : Fin lpqOrder10Cert1798.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1798 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1798 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1798 lpqOrder10Cert1798_valid x h

def lpqOrder10Cert1799 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4639,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 7, 8, 8, 2, 0, 2, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 1, 8, 9, 8, 7, 4, 8, 0, 0, 4, 4, 8, 9, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 6, 9, 9, 7, 9, 9, 1, 1, 2, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1799_valid : lpqSparseCertificateCheck lpqOrder10Cert1799 = true := by
  decide +kernel

theorem lpqOrder10Cert1799_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1799 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1799_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1799.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1799 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1799 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1799 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1799 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1799 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1799 lpqOrder10Cert1799_semantic_valid) s

theorem lpqOrder10Cert1799_real_primal_bound (x : Fin lpqOrder10Cert1799.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1799 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1799 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1799 lpqOrder10Cert1799_valid x h

def lpqOrder10Cert1800 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4640,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 7, 8, 8, 2, 0, 2, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 9, 8, 7, 4, 8, 0, 0, 4, 4, 8, 9, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1800_valid : lpqSparseCertificateCheck lpqOrder10Cert1800 = true := by
  decide +kernel

theorem lpqOrder10Cert1800_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1800 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1800_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1800.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1800 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1800 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1800 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1800 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1800 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1800 lpqOrder10Cert1800_semantic_valid) s

theorem lpqOrder10Cert1800_real_primal_bound (x : Fin lpqOrder10Cert1800.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1800 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1800 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1800 lpqOrder10Cert1800_valid x h

def lpqOrder10Cert1801 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4641,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 7, 8, 8, 2, 0, 2, 1, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 9, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 7, 8, 8, 0, 0, 8, 4, 6, 9, 6, 9, 9, 9, 1, 1, 4, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1801_valid : lpqSparseCertificateCheck lpqOrder10Cert1801 = true := by
  decide +kernel

theorem lpqOrder10Cert1801_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1801 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1801_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1801.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1801 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1801 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1801 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1801 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1801 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1801 lpqOrder10Cert1801_semantic_valid) s

theorem lpqOrder10Cert1801_real_primal_bound (x : Fin lpqOrder10Cert1801.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1801 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1801 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1801 lpqOrder10Cert1801_valid x h

def lpqOrder10Cert1802 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4642,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 7, 8, 8, 2, 0, 2, 0, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 9, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1802_valid : lpqSparseCertificateCheck lpqOrder10Cert1802 = true := by
  decide +kernel

theorem lpqOrder10Cert1802_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1802 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1802_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1802.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1802 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1802 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1802 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1802 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1802 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1802 lpqOrder10Cert1802_semantic_valid) s

theorem lpqOrder10Cert1802_real_primal_bound (x : Fin lpqOrder10Cert1802.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1802 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1802 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1802 lpqOrder10Cert1802_valid x h

def lpqOrder10Cert1803 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4643,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 0, 2, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1803_valid : lpqSparseCertificateCheck lpqOrder10Cert1803 = true := by
  decide +kernel

theorem lpqOrder10Cert1803_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1803 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1803_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1803.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1803 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1803 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1803 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1803 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1803 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1803 lpqOrder10Cert1803_semantic_valid) s

theorem lpqOrder10Cert1803_real_primal_bound (x : Fin lpqOrder10Cert1803.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1803 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1803 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1803 lpqOrder10Cert1803_valid x h

def lpqOrder10Cert1804 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4644,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 0, 0, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1804_valid : lpqSparseCertificateCheck lpqOrder10Cert1804 = true := by
  decide +kernel

theorem lpqOrder10Cert1804_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1804 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1804_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1804.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1804 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1804 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1804 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1804 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1804 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1804 lpqOrder10Cert1804_semantic_valid) s

theorem lpqOrder10Cert1804_real_primal_bound (x : Fin lpqOrder10Cert1804.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1804 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1804 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1804 lpqOrder10Cert1804_valid x h

def lpqOrder10Cert1805 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4645,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 9, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1805_valid : lpqSparseCertificateCheck lpqOrder10Cert1805 = true := by
  decide +kernel

theorem lpqOrder10Cert1805_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1805 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1805_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1805.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1805 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1805 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1805 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1805 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1805 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1805 lpqOrder10Cert1805_semantic_valid) s

theorem lpqOrder10Cert1805_real_primal_bound (x : Fin lpqOrder10Cert1805.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1805 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1805 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1805 lpqOrder10Cert1805_valid x h

def lpqOrder10Cert1806 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4646,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 9, 8, 9, 4, 8, 0, 0, 4, 4, 8, 9, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1806_valid : lpqSparseCertificateCheck lpqOrder10Cert1806 = true := by
  decide +kernel

theorem lpqOrder10Cert1806_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1806 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1806_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1806.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1806 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1806 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1806 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1806 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1806 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1806 lpqOrder10Cert1806_semantic_valid) s

theorem lpqOrder10Cert1806_real_primal_bound (x : Fin lpqOrder10Cert1806.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1806 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1806 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1806 lpqOrder10Cert1806_valid x h

def lpqOrder10Cert1807 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4648,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1807_valid : lpqSparseCertificateCheck lpqOrder10Cert1807 = true := by
  decide +kernel

theorem lpqOrder10Cert1807_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1807 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1807_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1807.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1807 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1807 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1807 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1807 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1807 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1807 lpqOrder10Cert1807_semantic_valid) s

theorem lpqOrder10Cert1807_real_primal_bound (x : Fin lpqOrder10Cert1807.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1807 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1807 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1807 lpqOrder10Cert1807_valid x h

def lpqOrder10Cert1808 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4649,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 0, 2, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1808_valid : lpqSparseCertificateCheck lpqOrder10Cert1808 = true := by
  decide +kernel

theorem lpqOrder10Cert1808_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1808 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1808_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1808.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1808 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1808 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1808 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1808 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1808 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1808 lpqOrder10Cert1808_semantic_valid) s

theorem lpqOrder10Cert1808_real_primal_bound (x : Fin lpqOrder10Cert1808.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1808 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1808 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1808 lpqOrder10Cert1808_valid x h

def lpqOrder10Cert1809 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4650,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 7, 8, 8, 2, 0, 2, 0, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1809_valid : lpqSparseCertificateCheck lpqOrder10Cert1809 = true := by
  decide +kernel

theorem lpqOrder10Cert1809_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1809 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1809_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1809.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1809 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1809 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1809 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1809 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1809 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1809 lpqOrder10Cert1809_semantic_valid) s

theorem lpqOrder10Cert1809_real_primal_bound (x : Fin lpqOrder10Cert1809.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1809 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1809 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1809 lpqOrder10Cert1809_valid x h

def lpqOrder10Cert1810 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4651,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1810_valid : lpqSparseCertificateCheck lpqOrder10Cert1810 = true := by
  decide +kernel

theorem lpqOrder10Cert1810_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1810 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1810_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1810.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1810 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1810 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1810 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1810 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1810 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1810 lpqOrder10Cert1810_semantic_valid) s

theorem lpqOrder10Cert1810_real_primal_bound (x : Fin lpqOrder10Cert1810.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1810 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1810 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1810 lpqOrder10Cert1810_valid x h

def lpqOrder10Cert1811 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4652,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1811_valid : lpqSparseCertificateCheck lpqOrder10Cert1811 = true := by
  decide +kernel

theorem lpqOrder10Cert1811_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1811 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1811_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1811.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1811 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1811 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1811 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1811 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1811 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1811 lpqOrder10Cert1811_semantic_valid) s

theorem lpqOrder10Cert1811_real_primal_bound (x : Fin lpqOrder10Cert1811.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1811 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1811 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1811 lpqOrder10Cert1811_valid x h

def lpqOrder10Cert1812 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4653,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 3, 3, 3, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 2, 6, 1, 6, 7, 9, 9, 1, 1, 1, 2, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 7, 8, 3, 9, 9, 0, 3, 3, 3, 6, 6, 9, 9, 4, 9, 2, 3, 2, 4, 6, 6, 9, 9, 9, 5, 2, 3, 2, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 2, 7, 7, 6, 7, 9, 9, 0, 7, 0, 3, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1812_valid : lpqSparseCertificateCheck lpqOrder10Cert1812 = true := by
  decide +kernel

theorem lpqOrder10Cert1812_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1812 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1812_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1812.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1812 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1812 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1812 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1812 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1812 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1812 lpqOrder10Cert1812_semantic_valid) s

theorem lpqOrder10Cert1812_real_primal_bound (x : Fin lpqOrder10Cert1812.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1812 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1812 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1812 lpqOrder10Cert1812_valid x h

def lpqOrder10Cert1813 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4654,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 0, 2, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 6, 6, 9, 9, 9, 5, 2, 3, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 3, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(0, 5), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1813_valid : lpqSparseCertificateCheck lpqOrder10Cert1813 = true := by
  decide +kernel

theorem lpqOrder10Cert1813_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1813 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1813_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1813.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1813 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1813 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1813 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1813 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1813 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1813 lpqOrder10Cert1813_semantic_valid) s

theorem lpqOrder10Cert1813_real_primal_bound (x : Fin lpqOrder10Cert1813.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1813 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1813 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1813 lpqOrder10Cert1813_valid x h

def lpqOrder10Cert1814 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4655,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 1, 2, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 6, 6, 9, 9, 9, 5, 2, 3, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(0, 5), (1, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1814_valid : lpqSparseCertificateCheck lpqOrder10Cert1814 = true := by
  decide +kernel

theorem lpqOrder10Cert1814_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1814 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1814_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1814.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1814 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1814 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1814 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1814 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1814 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1814 lpqOrder10Cert1814_semantic_valid) s

theorem lpqOrder10Cert1814_real_primal_bound (x : Fin lpqOrder10Cert1814.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1814 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1814 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1814 lpqOrder10Cert1814_valid x h

def lpqOrder10Cert1815 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4656,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 9, 8, 8, 2, 0, 2, 2, 7, 7, 9, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1815_valid : lpqSparseCertificateCheck lpqOrder10Cert1815 = true := by
  decide +kernel

theorem lpqOrder10Cert1815_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1815 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1815_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1815.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1815 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1815 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1815 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1815 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1815 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1815 lpqOrder10Cert1815_semantic_valid) s

theorem lpqOrder10Cert1815_real_primal_bound (x : Fin lpqOrder10Cert1815.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1815 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1815 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1815 lpqOrder10Cert1815_valid x h

def lpqOrder10Cert1816 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4657,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 2, 2, 6, 1, 6, 7, 8, 8, 1, 1, 2, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 6, 6, 8, 8, 4, 8, 2, 3, 4, 4, 6, 6, 8, 8, 8, 5, 2, 3, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 2, 2, 7, 7, 6, 7, 8, 8, 0, 7, 3, 3, 6, 6, 8, 8, 8, 8, 2, 3, 8, 2, 6, 6, 9, 9, 9, 9, 2, 3, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1816_valid : lpqSparseCertificateCheck lpqOrder10Cert1816 = true := by
  decide +kernel

theorem lpqOrder10Cert1816_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1816 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1816_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1816.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1816 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1816 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1816 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1816 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1816 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1816 lpqOrder10Cert1816_semantic_valid) s

theorem lpqOrder10Cert1816_real_primal_bound (x : Fin lpqOrder10Cert1816.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1816 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1816 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1816 lpqOrder10Cert1816_valid x h

def lpqOrder10Cert1817 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4658,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 2, 0, 6, 1, 6, 7, 9, 9, 1, 1, 2, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 9, 6, 8, 8, 4, 8, 2, 3, 4, 4, 9, 6, 8, 8, 8, 5, 2, 3, 5, 5, 6, 6, 6, 7, 9, 9, 6, 0, 2, 0, 7, 7, 6, 7, 9, 9, 0, 7, 3, 0, 6, 6, 8, 8, 8, 8, 2, 3, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1817_valid : lpqSparseCertificateCheck lpqOrder10Cert1817 = true := by
  decide +kernel

theorem lpqOrder10Cert1817_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1817 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1817_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1817.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1817 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1817 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1817 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1817 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1817 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1817 lpqOrder10Cert1817_semantic_valid) s

theorem lpqOrder10Cert1817_real_primal_bound (x : Fin lpqOrder10Cert1817.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1817 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1817 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1817 lpqOrder10Cert1817_valid x h

def lpqOrder10Cert1818 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4659,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 2, 0, 6, 1, 6, 7, 9, 9, 1, 1, 2, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 9, 9, 8, 8, 4, 8, 2, 3, 4, 4, 9, 9, 8, 8, 8, 5, 2, 3, 5, 5, 6, 6, 6, 7, 9, 9, 6, 0, 2, 0, 7, 7, 6, 7, 9, 9, 0, 7, 3, 0, 6, 6, 8, 8, 8, 8, 2, 3, 8, 2, 9, 9, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1818_valid : lpqSparseCertificateCheck lpqOrder10Cert1818 = true := by
  decide +kernel

theorem lpqOrder10Cert1818_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1818 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1818_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1818.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1818 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1818 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1818 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1818 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1818 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1818 lpqOrder10Cert1818_semantic_valid) s

theorem lpqOrder10Cert1818_real_primal_bound (x : Fin lpqOrder10Cert1818.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1818 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1818 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1818 lpqOrder10Cert1818_valid x h

def lpqOrder10Cert1819 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4661,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1819_valid : lpqSparseCertificateCheck lpqOrder10Cert1819 = true := by
  decide +kernel

theorem lpqOrder10Cert1819_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1819 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1819_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1819.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1819 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1819 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1819 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1819 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1819 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1819 lpqOrder10Cert1819_semantic_valid) s

theorem lpqOrder10Cert1819_real_primal_bound (x : Fin lpqOrder10Cert1819.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1819 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1819 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1819 lpqOrder10Cert1819_valid x h

def lpqOrder10Cert1820 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4662,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 0, 0, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1820_valid : lpqSparseCertificateCheck lpqOrder10Cert1820 = true := by
  decide +kernel

theorem lpqOrder10Cert1820_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1820 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1820_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1820.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1820 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1820 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1820 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1820 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1820 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1820 lpqOrder10Cert1820_semantic_valid) s

theorem lpqOrder10Cert1820_real_primal_bound (x : Fin lpqOrder10Cert1820.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1820 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1820 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1820 lpqOrder10Cert1820_valid x h

def lpqOrder10Cert1821 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4663,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 1, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 1, 7, 7, 6, 7, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1821_valid : lpqSparseCertificateCheck lpqOrder10Cert1821 = true := by
  decide +kernel

theorem lpqOrder10Cert1821_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1821 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1821_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1821.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1821 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1821 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1821 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1821 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1821 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1821 lpqOrder10Cert1821_semantic_valid) s

theorem lpqOrder10Cert1821_real_primal_bound (x : Fin lpqOrder10Cert1821.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1821 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1821 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1821 lpqOrder10Cert1821_valid x h

def lpqOrder10Cert1822 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4664,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 9, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1822_valid : lpqSparseCertificateCheck lpqOrder10Cert1822 = true := by
  decide +kernel

theorem lpqOrder10Cert1822_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1822 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1822_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1822.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1822 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1822 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1822 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1822 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1822 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1822 lpqOrder10Cert1822_semantic_valid) s

theorem lpqOrder10Cert1822_real_primal_bound (x : Fin lpqOrder10Cert1822.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1822 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1822 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1822 lpqOrder10Cert1822_valid x h

def lpqOrder10Cert1823 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4665,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 1, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1823_valid : lpqSparseCertificateCheck lpqOrder10Cert1823 = true := by
  decide +kernel

theorem lpqOrder10Cert1823_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1823 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1823_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1823.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1823 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1823 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1823 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1823 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1823 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1823 lpqOrder10Cert1823_semantic_valid) s

theorem lpqOrder10Cert1823_real_primal_bound (x : Fin lpqOrder10Cert1823.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1823 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1823 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1823 lpqOrder10Cert1823_valid x h

end Erdos23
