module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2784 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7864,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 8, 0, 1, 1, 1, 1, 9, 6, 2, 7, 8, 0, 2, 2, 2, 2, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 9, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 8, 0, 6, 1, 1, 1, 9, 7, 7, 7, 8, 0, 1, 7, 1, 1, 9, 8, 8, 7, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2784_valid : lpqSparseCertificateCheck lpqOrder10Cert2784 = true := by
  decide +kernel

theorem lpqOrder10Cert2784_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2784 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2784_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2784.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2784 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2784 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2784 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2784 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2784 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2784 lpqOrder10Cert2784_semantic_valid) s

theorem lpqOrder10Cert2784_real_primal_bound (x : Fin lpqOrder10Cert2784.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2784 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2784 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2784 lpqOrder10Cert2784_valid x h

def lpqOrder10Cert2785 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7867,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 0, 0, 0, 7, 6, 2, 7, 8, 9, 0, 2, 2, 2, 7, 6, 7, 3, 8, 9, 0, 3, 3, 3, 8, 6, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 9, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2785_valid : lpqSparseCertificateCheck lpqOrder10Cert2785 = true := by
  decide +kernel

theorem lpqOrder10Cert2785_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2785 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2785_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2785.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2785 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2785 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2785 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2785 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2785 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2785 lpqOrder10Cert2785_semantic_valid) s

theorem lpqOrder10Cert2785_real_primal_bound (x : Fin lpqOrder10Cert2785.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2785 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2785 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2785 lpqOrder10Cert2785_valid x h

def lpqOrder10Cert2786 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7868,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 1, 2, 2, 4, 0, 4, 3, 3, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 2, 7, 7, 8, 3, 8, 0, 1, 3, 0, 0, 8, 8, 8, 7, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 8, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(2, 3), (3, 4), (5, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2786_valid : lpqSparseCertificateCheck lpqOrder10Cert2786 = true := by
  decide +kernel

theorem lpqOrder10Cert2786_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2786 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2786_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2786.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2786 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2786 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2786 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2786 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2786 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2786 lpqOrder10Cert2786_semantic_valid) s

theorem lpqOrder10Cert2786_real_primal_bound (x : Fin lpqOrder10Cert2786.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2786 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2786 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2786 lpqOrder10Cert2786_valid x h

def lpqOrder10Cert2787 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7869,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 1, 1, 8, 8, 8, 7, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 1, 1, 8, 0, 9, 9, 9, 7, 9, 0, 1, 1, 0, 9],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(20, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2787_valid : lpqSparseCertificateCheck lpqOrder10Cert2787 = true := by
  decide +kernel

theorem lpqOrder10Cert2787_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2787 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2787_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2787.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2787 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2787 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2787 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2787 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2787 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2787 lpqOrder10Cert2787_semantic_valid) s

theorem lpqOrder10Cert2787_real_primal_bound (x : Fin lpqOrder10Cert2787.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2787 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2787 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2787 lpqOrder10Cert2787_valid x h

def lpqOrder10Cert2788 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7870,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 2, 2, 8, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2788_valid : lpqSparseCertificateCheck lpqOrder10Cert2788 = true := by
  decide +kernel

theorem lpqOrder10Cert2788_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2788 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2788_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2788.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2788 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2788 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2788 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2788 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2788 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2788 lpqOrder10Cert2788_semantic_valid) s

theorem lpqOrder10Cert2788_real_primal_bound (x : Fin lpqOrder10Cert2788.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2788 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2788 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2788 lpqOrder10Cert2788_valid x h

def lpqOrder10Cert2789 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7871,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 2, 2, 9, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2789_valid : lpqSparseCertificateCheck lpqOrder10Cert2789 = true := by
  decide +kernel

theorem lpqOrder10Cert2789_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2789 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2789_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2789.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2789 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2789 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2789 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2789 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2789 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2789 lpqOrder10Cert2789_semantic_valid) s

theorem lpqOrder10Cert2789_real_primal_bound (x : Fin lpqOrder10Cert2789.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2789 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2789 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2789 lpqOrder10Cert2789_valid x h

def lpqOrder10Cert2790 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7877,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 2, 9, 6, 2, 7, 9, 0, 2, 2, 1, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 1, 4, 4, 5, 8, 9, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 2, 8, 7, 7, 7, 8, 0, 1, 7, 1, 2, 8, 8, 9, 8, 8, 0, 1, 1, 8, 0, 9, 8, 9, 9, 9, 0, 2, 2, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2790_valid : lpqSparseCertificateCheck lpqOrder10Cert2790 = true := by
  decide +kernel

theorem lpqOrder10Cert2790_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2790 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2790_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2790.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2790 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2790 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2790 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2790 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2790 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2790 lpqOrder10Cert2790_semantic_valid) s

theorem lpqOrder10Cert2790_real_primal_bound (x : Fin lpqOrder10Cert2790.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2790 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2790 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2790 lpqOrder10Cert2790_valid x h

def lpqOrder10Cert2791 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7878,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 9, 6, 2, 7, 9, 0, 2, 2, 1, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 9, 8, 4, 0, 1, 1, 4, 4, 5, 8, 9, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 9, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2791_valid : lpqSparseCertificateCheck lpqOrder10Cert2791 = true := by
  decide +kernel

theorem lpqOrder10Cert2791_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2791 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2791_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2791.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2791 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2791 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2791 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2791 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2791 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2791 lpqOrder10Cert2791_semantic_valid) s

theorem lpqOrder10Cert2791_real_primal_bound (x : Fin lpqOrder10Cert2791.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2791 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2791 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2791 lpqOrder10Cert2791_valid x h

def lpqOrder10Cert2792 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7881,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 1, 3, 3, 3, 2, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 1, 1, 1, 7, 7, 6, 3, 8, 0, 1, 3, 3, 3, 8, 8, 6, 8, 4, 0, 1, 0, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 6, 7, 8, 0, 1, 7, 0, 0, 8, 8, 6, 8, 8, 0, 1, 0, 8, 0, 9, 9, 6, 9, 9, 0, 1, 0, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2792_valid : lpqSparseCertificateCheck lpqOrder10Cert2792 = true := by
  decide +kernel

theorem lpqOrder10Cert2792_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2792 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2792_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2792.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2792 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2792 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2792 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2792 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2792 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2792 lpqOrder10Cert2792_semantic_valid) s

theorem lpqOrder10Cert2792_real_primal_bound (x : Fin lpqOrder10Cert2792.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2792 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2792 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2792 lpqOrder10Cert2792_valid x h

def lpqOrder10Cert2793 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7883,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 8, 0, 1, 1, 1, 1, 9, 6, 2, 7, 8, 0, 2, 2, 2, 2, 9, 7, 7, 3, 8, 0, 1, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 8, 0, 6, 1, 1, 1, 9, 7, 7, 7, 8, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2793_valid : lpqSparseCertificateCheck lpqOrder10Cert2793 = true := by
  decide +kernel

theorem lpqOrder10Cert2793_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2793 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2793_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2793.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2793 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2793 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2793 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2793 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2793 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2793 lpqOrder10Cert2793_semantic_valid) s

theorem lpqOrder10Cert2793_real_primal_bound (x : Fin lpqOrder10Cert2793.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2793 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2793 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2793 lpqOrder10Cert2793_valid x h

def lpqOrder10Cert2794 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7885,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 7, 8, 0, 2, 2, 2, 2, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2794_valid : lpqSparseCertificateCheck lpqOrder10Cert2794 = true := by
  decide +kernel

theorem lpqOrder10Cert2794_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2794 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2794_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2794.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2794 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2794 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2794 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2794 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2794 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2794 lpqOrder10Cert2794_semantic_valid) s

theorem lpqOrder10Cert2794_real_primal_bound (x : Fin lpqOrder10Cert2794.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2794 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2794 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2794 lpqOrder10Cert2794_valid x h

def lpqOrder10Cert2795 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7896,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 7, 6, 2, 7, 9, 0, 2, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2795_valid : lpqSparseCertificateCheck lpqOrder10Cert2795 = true := by
  decide +kernel

theorem lpqOrder10Cert2795_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2795 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2795_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2795.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2795 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2795 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2795 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2795 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2795 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2795 lpqOrder10Cert2795_semantic_valid) s

theorem lpqOrder10Cert2795_real_primal_bound (x : Fin lpqOrder10Cert2795.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2795 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2795 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2795 lpqOrder10Cert2795_valid x h

def lpqOrder10Cert2796 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7898,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 7, 0, 0, 0, 0, 0, 6, 1, 7, 7, 7, 0, 1, 1, 1, 0, 7, 7, 2, 7, 7, 0, 0, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 0, 5, 6, 7, 7, 7, 5, 0, 0, 0, 0, 6, 6, 7, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 6, 9, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2796_valid : lpqSparseCertificateCheck lpqOrder10Cert2796 = true := by
  decide +kernel

theorem lpqOrder10Cert2796_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2796 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2796_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2796.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2796 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2796 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2796 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2796 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2796 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2796 lpqOrder10Cert2796_semantic_valid) s

theorem lpqOrder10Cert2796_real_primal_bound (x : Fin lpqOrder10Cert2796.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2796 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2796 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2796 lpqOrder10Cert2796_valid x h

def lpqOrder10Cert2797 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7899,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 6, 7, 9, 0, 1, 1, 1, 1, 7, 6, 2, 7, 9, 0, 2, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 3, 0, 9, 9, 9, 7, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 6, 7, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2797_valid : lpqSparseCertificateCheck lpqOrder10Cert2797 = true := by
  decide +kernel

theorem lpqOrder10Cert2797_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2797 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2797_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2797.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2797 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2797 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2797 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2797 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2797 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2797 lpqOrder10Cert2797_semantic_valid) s

theorem lpqOrder10Cert2797_real_primal_bound (x : Fin lpqOrder10Cert2797.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2797 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2797 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2797 lpqOrder10Cert2797_valid x h

def lpqOrder10Cert2798 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7900,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 7, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2798_valid : lpqSparseCertificateCheck lpqOrder10Cert2798 = true := by
  decide +kernel

theorem lpqOrder10Cert2798_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2798 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2798_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2798.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2798 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2798 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2798 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2798 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2798 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2798 lpqOrder10Cert2798_semantic_valid) s

theorem lpqOrder10Cert2798_real_primal_bound (x : Fin lpqOrder10Cert2798.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2798 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2798 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2798 lpqOrder10Cert2798_valid x h

def lpqOrder10Cert2799 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7902,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 0, 7, 1, 6, 7, 8, 0, 1, 1, 1, 1, 7, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 0, 7, 6, 6, 7, 8, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2799_valid : lpqSparseCertificateCheck lpqOrder10Cert2799 = true := by
  decide +kernel

theorem lpqOrder10Cert2799_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2799 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2799_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2799.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2799 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2799 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2799 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2799 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2799 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2799 lpqOrder10Cert2799_semantic_valid) s

theorem lpqOrder10Cert2799_real_primal_bound (x : Fin lpqOrder10Cert2799.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2799 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2799 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2799 lpqOrder10Cert2799_valid x h

def lpqOrder10Cert2800 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7908,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0, 5, 5, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 1, 1, 1, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 3, 7, 1, 6, 8, 9, 0, 1, 1, 1, 3, 7, 6, 2, 8, 9, 0, 2, 2, 2, 3, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 8, 8, 8, 9, 4, 0, 1, 0, 3, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 3, 7, 6, 6, 8, 9, 0, 6, 1, 1, 3, 7, 7, 7, 8, 9, 0, 1, 7, 0, 3, 8, 8, 8, 8, 9, 0, 1, 0, 8, 3, 8, 8, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2800_valid : lpqSparseCertificateCheck lpqOrder10Cert2800 = true := by
  decide +kernel

theorem lpqOrder10Cert2800_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2800 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2800_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2800.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2800 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2800 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2800 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2800 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2800 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2800 lpqOrder10Cert2800_semantic_valid) s

theorem lpqOrder10Cert2800_real_primal_bound (x : Fin lpqOrder10Cert2800.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2800 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2800 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2800 lpqOrder10Cert2800_valid x h

def lpqOrder10Cert2801 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7909,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 4, 3, 1, 1, 3, 5, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 5, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 3, 7, 1, 6, 8, 8, 0, 1, 1, 1, 3, 7, 6, 2, 8, 8, 0, 2, 2, 1, 3, 8, 8, 7, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 3, 7, 6, 6, 8, 8, 0, 6, 1, 1, 3, 7, 7, 7, 8, 8, 0, 1, 7, 0, 3, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 8, 8, 7, 9, 9, 0, 1, 0, 3, 9],
  demands := [(2, 3), (2, 4), (5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (99, ((25 : ℚ) / (2 : ℚ))), (268, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2801_valid : lpqSparseCertificateCheck lpqOrder10Cert2801 = true := by
  decide +kernel

theorem lpqOrder10Cert2801_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2801 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2801_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2801.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2801 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2801 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2801 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2801 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2801 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2801 lpqOrder10Cert2801_semantic_valid) s

theorem lpqOrder10Cert2801_real_primal_bound (x : Fin lpqOrder10Cert2801.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2801 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2801 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2801 lpqOrder10Cert2801_valid x h

def lpqOrder10Cert2802 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7910,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 1, 3, 5, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 5, 5, 0, 4, 2, 4, 6, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 1, 3, 7, 1, 6, 8, 8, 0, 1, 1, 1, 3, 7, 6, 2, 8, 8, 0, 2, 2, 2, 3, 7, 8, 8, 3, 8, 0, 1, 1, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 1, 3, 7, 6, 6, 8, 8, 0, 6, 1, 1, 3, 7, 7, 7, 8, 8, 0, 1, 7, 1, 3, 7, 8, 8, 8, 8, 0, 1, 1, 8, 3, 7, 8, 8, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 3), (0, 4), (5, 6), (5, 8), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(396, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2802_valid : lpqSparseCertificateCheck lpqOrder10Cert2802 = true := by
  decide +kernel

theorem lpqOrder10Cert2802_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2802 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2802_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2802.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2802 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2802 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2802 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2802 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2802 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2802 lpqOrder10Cert2802_semantic_valid) s

theorem lpqOrder10Cert2802_real_primal_bound (x : Fin lpqOrder10Cert2802.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2802 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2802 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2802 lpqOrder10Cert2802_valid x h

def lpqOrder10Cert2803 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7911,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 3, 7, 1, 6, 8, 8, 0, 1, 1, 1, 3, 7, 6, 2, 8, 8, 0, 2, 2, 2, 3, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 3, 7, 6, 6, 8, 8, 0, 6, 1, 1, 3, 7, 7, 7, 8, 8, 0, 1, 7, 0, 3, 8, 8, 8, 8, 8, 0, 1, 0, 8, 3, 8, 8, 8, 9, 9, 0, 1, 0, 3, 9],
  demands := [(5, 6), (5, 9), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(256, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2803_valid : lpqSparseCertificateCheck lpqOrder10Cert2803 = true := by
  decide +kernel

theorem lpqOrder10Cert2803_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2803 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2803_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2803.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2803 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2803 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2803 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2803 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2803 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2803 lpqOrder10Cert2803_semantic_valid) s

theorem lpqOrder10Cert2803_real_primal_bound (x : Fin lpqOrder10Cert2803.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2803 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2803 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2803 lpqOrder10Cert2803_valid x h

def lpqOrder10Cert2804 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7914,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 4, 1, 2, 2, 0, 2, 5, 5, 3, 1, 6, 1, 4, 2, 2, 0, 5, 5, 3, 1, 6, 1, 4, 3, 5, 5, 0, 2, 2, 6, 1, 4, 1, 3, 5, 5, 2, 0, 2, 6, 1, 4, 1, 1, 3, 3, 2, 2, 0, 4, 3, 2, 1, 3, 1, 1, 6, 6, 4, 0, 7, 2, 5, 4, 6, 6, 1, 1, 3, 7, 0, 5, 2, 1, 1, 1, 4, 4, 2, 2, 5, 0, 3, 2, 4, 4, 1, 1, 1, 5, 2, 3, 0],
  parents := [0, 8, 8, 9, 9, 0, 1, 3, 0, 5, 8, 1, 6, 9, 9, 0, 1, 3, 1, 5, 8, 6, 2, 9, 9, 0, 2, 3, 2, 5, 5, 8, 8, 3, 7, 9, 1, 3, 0, 3, 5, 8, 8, 7, 4, 9, 1, 4, 0, 4, 5, 8, 8, 9, 9, 5, 1, 3, 0, 5, 8, 6, 6, 9, 9, 0, 6, 3, 1, 5, 5, 8, 8, 7, 7, 9, 1, 7, 0, 3, 8, 8, 8, 9, 9, 0, 1, 3, 8, 5, 5, 8, 8, 9, 9, 9, 1, 3, 0, 9],
  demands := [(0, 7), (1, 7), (1, 9), (2, 7), (2, 9), (3, 6), (3, 8), (4, 6), (4, 8), (5, 6)],
  weights := [25, 49, 25, 49, 25, 49, 25, 49, 25, 25],
  dualCuts := [(348, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2804_valid : lpqSparseCertificateCheck lpqOrder10Cert2804 = true := by
  decide +kernel

theorem lpqOrder10Cert2804_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2804 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2804_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2804.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2804 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2804 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2804 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2804 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2804 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2804 lpqOrder10Cert2804_semantic_valid) s

theorem lpqOrder10Cert2804_real_primal_bound (x : Fin lpqOrder10Cert2804.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2804 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2804 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2804 lpqOrder10Cert2804_valid x h

def lpqOrder10Cert2805 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7918,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 6, 2, 2, 1, 5, 5, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 6, 2, 0, 4, 4, 7, 1, 1, 5, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 5, 7, 3, 3, 0, 6, 6, 2, 4, 5, 1, 1, 3, 3, 6, 0, 2, 4, 2, 5, 1, 1, 3, 3, 6, 2, 0, 4, 2, 1, 3, 5, 1, 1, 2, 4, 4, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 6, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 9, 9, 0, 1, 1, 3, 1, 8, 6, 2, 9, 9, 0, 2, 2, 3, 1, 8, 9, 6, 3, 8, 0, 1, 1, 3, 3, 8, 9, 6, 8, 4, 0, 1, 1, 4, 4, 5, 9, 6, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 9, 9, 0, 6, 1, 3, 1, 8, 7, 7, 9, 9, 0, 1, 7, 3, 1, 8, 9, 6, 8, 8, 0, 1, 1, 8, 3, 8, 9, 6, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 1), (0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 8), (7, 8)],
  weights := [25, 49, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2805_valid : lpqSparseCertificateCheck lpqOrder10Cert2805 = true := by
  decide +kernel

theorem lpqOrder10Cert2805_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2805 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2805_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2805.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2805 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2805 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2805 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2805 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2805 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2805 lpqOrder10Cert2805_semantic_valid) s

theorem lpqOrder10Cert2805_real_primal_bound (x : Fin lpqOrder10Cert2805.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2805 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2805 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2805 lpqOrder10Cert2805_valid x h

def lpqOrder10Cert2806 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7920,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 5, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 6, 4, 1, 1, 3, 3, 3, 2, 0, 2, 4, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 0, 0, 1, 2, 1, 6, 1, 7, 9, 9, 0, 1, 1, 2, 1, 6, 7, 2, 8, 8, 0, 1, 2, 2, 1, 6, 9, 8, 3, 8, 0, 1, 2, 3, 3, 6, 9, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 7, 9, 9, 5, 0, 1, 2, 1, 6, 6, 7, 9, 9, 0, 6, 1, 2, 1, 6, 7, 7, 9, 9, 0, 1, 7, 2, 1, 6, 7, 8, 8, 8, 0, 1, 2, 8, 3, 6, 9, 7, 9, 9, 0, 1, 1, 3, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2806_valid : lpqSparseCertificateCheck lpqOrder10Cert2806 = true := by
  decide +kernel

theorem lpqOrder10Cert2806_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2806 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2806_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2806.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2806 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2806 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2806 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2806 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2806 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2806 lpqOrder10Cert2806_semantic_valid) s

theorem lpqOrder10Cert2806_real_primal_bound (x : Fin lpqOrder10Cert2806.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2806 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2806 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2806 lpqOrder10Cert2806_valid x h

def lpqOrder10Cert2807 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7921,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 5, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 4, 4, 4, 1, 1, 3, 3, 5, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 3, 7, 1, 6, 8, 8, 8, 1, 1, 6, 3, 7, 6, 2, 8, 8, 8, 2, 2, 6, 3, 5, 6, 6, 3, 8, 8, 8, 0, 3, 3, 5, 6, 6, 8, 4, 8, 8, 0, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 3, 7, 6, 6, 8, 8, 8, 6, 1, 6, 3, 7, 7, 7, 8, 8, 0, 1, 7, 5, 3, 5, 6, 6, 8, 8, 8, 8, 0, 8, 3, 5, 6, 6, 9, 9, 8, 8, 0, 3, 9],
  demands := [(0, 9), (1, 9), (2, 9), (3, 7), (4, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2807_valid : lpqSparseCertificateCheck lpqOrder10Cert2807 = true := by
  decide +kernel

theorem lpqOrder10Cert2807_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2807 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2807_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2807.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2807 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2807 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2807 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2807 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2807 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2807 lpqOrder10Cert2807_semantic_valid) s

theorem lpqOrder10Cert2807_real_primal_bound (x : Fin lpqOrder10Cert2807.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2807 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2807 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2807 lpqOrder10Cert2807_valid x h

def lpqOrder10Cert2808 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7922,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 1, 1, 2, 0, 2, 4, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 4, 5, 1, 3, 3, 4, 4, 2, 2, 0, 4, 5, 1, 3, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 5, 3, 0, 4, 2, 2, 3, 3, 1, 1, 1, 3, 4, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 7, 9, 0, 2, 0, 0, 6, 1, 8, 7, 7, 9, 1, 2, 1, 0, 8, 8, 2, 7, 7, 9, 0, 2, 2, 2, 8, 8, 7, 3, 7, 9, 0, 3, 2, 2, 8, 8, 7, 7, 4, 9, 0, 4, 2, 2, 9, 6, 9, 7, 7, 5, 0, 2, 0, 5, 6, 6, 8, 7, 7, 9, 6, 2, 0, 0, 8, 8, 7, 7, 7, 9, 0, 7, 2, 2, 8, 8, 8, 7, 7, 9, 0, 2, 8, 0, 9, 6, 9, 7, 7, 9, 0, 2, 0, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(76, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2808_valid : lpqSparseCertificateCheck lpqOrder10Cert2808 = true := by
  decide +kernel

theorem lpqOrder10Cert2808_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2808 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2808_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2808.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2808 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2808 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2808 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2808 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2808 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2808 lpqOrder10Cert2808_semantic_valid) s

theorem lpqOrder10Cert2808_real_primal_bound (x : Fin lpqOrder10Cert2808.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2808 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2808 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2808 lpqOrder10Cert2808_valid x h

def lpqOrder10Cert2809 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7923,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 3, 1, 1, 2, 0, 4, 6, 6, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 1, 4, 6, 2, 0, 2, 4, 5, 1, 3, 3, 4, 6, 2, 2, 0, 4, 5, 1, 3, 3, 2, 4, 2, 4, 4, 0, 3, 3, 1, 1, 1, 1, 3, 5, 5, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 7, 8, 0, 2, 0, 0, 6, 1, 8, 7, 7, 8, 1, 2, 0, 0, 8, 6, 2, 7, 7, 8, 0, 2, 2, 2, 8, 6, 7, 3, 7, 8, 0, 3, 2, 2, 8, 6, 7, 7, 4, 8, 0, 4, 2, 2, 8, 6, 8, 7, 7, 5, 0, 2, 5, 5, 6, 6, 8, 7, 7, 8, 6, 2, 0, 0, 8, 6, 7, 7, 7, 8, 0, 7, 2, 2, 8, 6, 8, 7, 7, 8, 0, 2, 8, 0, 9, 6, 9, 7, 7, 9, 0, 2, 0, 9],
  demands := [(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 49, 49, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (76, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2809_valid : lpqSparseCertificateCheck lpqOrder10Cert2809 = true := by
  decide +kernel

theorem lpqOrder10Cert2809_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2809 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2809_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2809.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2809 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2809 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2809 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2809 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2809 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2809 lpqOrder10Cert2809_semantic_valid) s

theorem lpqOrder10Cert2809_real_primal_bound (x : Fin lpqOrder10Cert2809.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2809 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2809 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2809 lpqOrder10Cert2809_valid x h

def lpqOrder10Cert2810 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7924,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 9), (4, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 2, 3, 3, 3, 0, 2, 4, 4, 2, 4, 1, 3, 3, 3, 2, 0, 4, 4, 2, 4, 1, 1, 3, 3, 4, 4, 0, 4, 2, 2, 3, 3, 1, 1, 4, 4, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 4, 4, 2, 2, 2, 0, 3, 2, 2, 2, 1, 1, 3, 3, 1, 3, 0],
  parents := [0, 7, 7, 9, 9, 0, 1, 0, 0, 7, 7, 1, 6, 9, 9, 0, 1, 1, 1, 7, 7, 6, 2, 9, 9, 0, 2, 2, 2, 7, 7, 7, 7, 3, 9, 0, 1, 9, 0, 3, 7, 7, 7, 9, 4, 0, 1, 9, 0, 4, 5, 7, 7, 9, 9, 5, 1, 0, 0, 7, 7, 6, 6, 9, 9, 0, 6, 1, 1, 7, 7, 7, 7, 9, 9, 0, 1, 7, 0, 7, 8, 8, 8, 9, 9, 0, 1, 0, 8, 7, 7, 7, 7, 9, 9, 0, 1, 9, 0, 9],
  demands := [(3, 5), (3, 6), (3, 8), (4, 5), (4, 6), (4, 8), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2810_valid : lpqSparseCertificateCheck lpqOrder10Cert2810 = true := by
  decide +kernel

theorem lpqOrder10Cert2810_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2810 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2810_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2810.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2810 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2810 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2810 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2810 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2810 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2810 lpqOrder10Cert2810_semantic_valid) s

theorem lpqOrder10Cert2810_real_primal_bound (x : Fin lpqOrder10Cert2810.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2810 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2810 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2810 lpqOrder10Cert2810_valid x h

def lpqOrder10Cert2811 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7927,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 5, 1, 2, 4, 4, 4, 2, 0, 3, 3, 5, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 5, 5, 2, 2, 0, 4, 1, 3, 3, 3, 1, 1, 2, 2, 4, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 7, 9, 9, 0, 2, 2, 0, 7, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 6, 7, 7, 4, 9, 0, 0, 1, 4, 9, 6, 7, 7, 9, 5, 0, 0, 1, 5, 6, 6, 7, 7, 9, 9, 6, 0, 1, 0, 7, 6, 7, 7, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 0, 9, 6, 7, 7, 9, 9, 0, 0, 1, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2811_valid : lpqSparseCertificateCheck lpqOrder10Cert2811 = true := by
  decide +kernel

theorem lpqOrder10Cert2811_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2811 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2811_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2811.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2811 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2811 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2811 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2811 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2811 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2811 lpqOrder10Cert2811_semantic_valid) s

theorem lpqOrder10Cert2811_real_primal_bound (x : Fin lpqOrder10Cert2811.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2811 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2811 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2811 lpqOrder10Cert2811_valid x h

def lpqOrder10Cert2812 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7928,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 9), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 4, 1, 2, 2, 0, 2, 3, 3, 3, 1, 4, 1, 2, 2, 2, 0, 3, 3, 3, 1, 4, 1, 2, 3, 3, 3, 0, 2, 2, 4, 1, 2, 1, 3, 3, 3, 2, 0, 2, 4, 1, 2, 1, 1, 3, 3, 2, 2, 0, 4, 3, 2, 1, 3, 1, 1, 4, 4, 4, 0, 5, 2, 3, 4, 4, 4, 1, 1, 3, 5, 0, 3, 2, 1, 1, 1, 2, 2, 2, 2, 3, 0, 1, 2, 2, 2, 1, 1, 1, 3, 2, 1, 0],
  parents := [0, 8, 8, 9, 9, 0, 1, 3, 0, 5, 8, 1, 6, 9, 9, 0, 1, 3, 1, 8, 8, 6, 2, 9, 9, 0, 2, 3, 2, 8, 5, 8, 8, 3, 7, 9, 1, 3, 9, 3, 5, 8, 8, 7, 4, 9, 1, 4, 9, 4, 5, 8, 8, 9, 9, 5, 1, 3, 0, 5, 8, 6, 6, 9, 9, 0, 6, 3, 1, 8, 5, 8, 8, 7, 7, 9, 1, 7, 9, 3, 8, 8, 8, 9, 9, 0, 1, 3, 8, 8, 5, 8, 8, 9, 9, 9, 1, 3, 9, 9],
  demands := [(0, 7), (1, 7), (2, 7), (3, 6), (4, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2812_valid : lpqSparseCertificateCheck lpqOrder10Cert2812 = true := by
  decide +kernel

theorem lpqOrder10Cert2812_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2812 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2812_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2812.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2812 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2812 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2812 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2812 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2812 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2812 lpqOrder10Cert2812_semantic_valid) s

theorem lpqOrder10Cert2812_real_primal_bound (x : Fin lpqOrder10Cert2812.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2812 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2812 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2812 lpqOrder10Cert2812_valid x h

def lpqOrder10Cert2813 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7929,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 1, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 8, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 2, 1, 1, 8, 8, 6, 3, 8, 0, 1, 1, 3, 3, 8, 8, 6, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 8, 8, 0, 6, 1, 1, 1, 8, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 1, 8, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(18, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2813_valid : lpqSparseCertificateCheck lpqOrder10Cert2813 = true := by
  decide +kernel

theorem lpqOrder10Cert2813_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2813 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2813_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2813.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2813 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2813 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2813 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2813 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2813 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2813 lpqOrder10Cert2813_semantic_valid) s

theorem lpqOrder10Cert2813_real_primal_bound (x : Fin lpqOrder10Cert2813.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2813 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2813 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2813 lpqOrder10Cert2813_valid x h

def lpqOrder10Cert2814 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7930,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 1, 1, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 6, 7, 2, 8, 8, 0, 1, 2, 2, 1, 6, 8, 8, 3, 8, 0, 1, 1, 3, 3, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 1, 1, 6, 6, 7, 8, 8, 0, 6, 1, 1, 1, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 7, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2814_valid : lpqSparseCertificateCheck lpqOrder10Cert2814 = true := by
  decide +kernel

theorem lpqOrder10Cert2814_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2814 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2814_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2814.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2814 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2814 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2814 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2814 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2814 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2814 lpqOrder10Cert2814_semantic_valid) s

theorem lpqOrder10Cert2814_real_primal_bound (x : Fin lpqOrder10Cert2814.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2814 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2814 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2814 lpqOrder10Cert2814_valid x h

def lpqOrder10Cert2815 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7931,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 4, 4, 4, 1, 1, 3, 3, 3, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 3, 7, 1, 6, 8, 8, 8, 1, 1, 6, 3, 7, 6, 2, 8, 8, 8, 2, 2, 6, 3, 5, 6, 6, 3, 8, 8, 8, 8, 3, 3, 5, 6, 6, 8, 4, 8, 8, 8, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 3, 7, 6, 6, 8, 8, 8, 6, 1, 6, 3, 7, 7, 7, 8, 8, 0, 1, 7, 7, 3, 5, 6, 6, 8, 8, 8, 8, 8, 8, 3, 5, 6, 6, 9, 9, 8, 8, 8, 3, 9],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(268, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2815_valid : lpqSparseCertificateCheck lpqOrder10Cert2815 = true := by
  decide +kernel

theorem lpqOrder10Cert2815_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2815 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2815_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2815.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2815 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2815 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2815 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2815 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2815 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2815 lpqOrder10Cert2815_semantic_valid) s

theorem lpqOrder10Cert2815_real_primal_bound (x : Fin lpqOrder10Cert2815.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2815 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2815 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2815 lpqOrder10Cert2815_valid x h

def lpqOrder10Cert2816 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7932,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 2, 4, 4, 4, 0, 2, 3, 3, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 7, 9, 9, 0, 2, 2, 0, 7, 8, 7, 3, 9, 9, 0, 3, 3, 0, 9, 6, 7, 7, 4, 9, 0, 0, 0, 4, 9, 6, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 9, 9, 6, 0, 0, 0, 7, 6, 7, 7, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 6, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2816_valid : lpqSparseCertificateCheck lpqOrder10Cert2816 = true := by
  decide +kernel

theorem lpqOrder10Cert2816_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2816 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2816_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2816.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2816 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2816 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2816 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2816 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2816 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2816 lpqOrder10Cert2816_semantic_valid) s

theorem lpqOrder10Cert2816_real_primal_bound (x : Fin lpqOrder10Cert2816.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2816 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2816 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2816 lpqOrder10Cert2816_valid x h

def lpqOrder10Cert2817 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7933,
  edges := [(0, 5), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 1, 3, 3, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 5, 3, 3, 5, 0, 6, 2, 4, 4, 5, 1, 3, 3, 5, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 2, 2, 7, 1, 8, 8, 9, 0, 1, 2, 1, 2, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 3, 7, 8, 9, 9, 4, 0, 1, 2, 2, 4, 5, 8, 7, 7, 9, 5, 1, 0, 2, 2, 7, 6, 8, 8, 9, 0, 6, 2, 1, 2, 7, 8, 7, 7, 9, 0, 1, 7, 2, 2, 7, 8, 8, 8, 9, 0, 1, 2, 8, 2, 7, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 4), (1, 4), (5, 6), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(33, ((49 : ℚ) / (2 : ℚ))), (462, ((1 : ℚ) / (2 : ℚ))), (495, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2817_valid : lpqSparseCertificateCheck lpqOrder10Cert2817 = true := by
  decide +kernel

theorem lpqOrder10Cert2817_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2817 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2817_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2817.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2817 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2817 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2817 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2817 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2817 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2817 lpqOrder10Cert2817_semantic_valid) s

theorem lpqOrder10Cert2817_real_primal_bound (x : Fin lpqOrder10Cert2817.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2817 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2817 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2817 lpqOrder10Cert2817_valid x h

def lpqOrder10Cert2818 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7934,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 1, 4, 2, 0, 2, 4, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 4, 2, 0, 5, 5, 1, 3, 3, 1, 3, 5, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 5, 4, 0, 4, 2, 2, 3, 3, 3, 1, 1, 4, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 7, 0, 1, 3, 0, 1, 8, 1, 6, 8, 7, 0, 1, 3, 1, 1, 8, 6, 2, 9, 7, 0, 2, 3, 1, 2, 8, 8, 9, 3, 7, 0, 1, 3, 3, 3, 8, 8, 9, 7, 4, 0, 1, 4, 3, 3, 5, 8, 6, 8, 7, 5, 1, 3, 0, 1, 8, 6, 6, 8, 7, 0, 6, 3, 1, 1, 8, 8, 9, 7, 7, 0, 1, 7, 3, 3, 8, 8, 6, 8, 7, 0, 1, 3, 8, 1, 8, 9, 9, 9, 7, 0, 1, 3, 1, 9],
  demands := [(0, 2), (0, 4), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (2 : ℚ))), (291, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2818_valid : lpqSparseCertificateCheck lpqOrder10Cert2818 = true := by
  decide +kernel

theorem lpqOrder10Cert2818_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2818 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2818_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2818.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2818 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2818 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2818 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2818 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2818 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2818 lpqOrder10Cert2818_semantic_valid) s

theorem lpqOrder10Cert2818_real_primal_bound (x : Fin lpqOrder10Cert2818.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2818 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2818 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2818 lpqOrder10Cert2818_valid x h

def lpqOrder10Cert2819 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7935,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 4, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 2, 2, 4, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 8, 7, 9, 0, 1, 0, 0, 3, 7, 1, 6, 7, 9, 0, 1, 1, 1, 3, 8, 6, 2, 8, 9, 0, 2, 1, 2, 3, 7, 7, 8, 3, 9, 0, 1, 3, 3, 3, 7, 7, 8, 9, 4, 0, 1, 3, 3, 4, 5, 7, 8, 7, 9, 5, 1, 0, 0, 3, 7, 6, 6, 7, 9, 0, 6, 1, 1, 3, 7, 7, 8, 7, 9, 0, 1, 7, 0, 3, 8, 8, 8, 8, 9, 0, 1, 0, 8, 3, 7, 7, 8, 9, 9, 0, 1, 3, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2819_valid : lpqSparseCertificateCheck lpqOrder10Cert2819 = true := by
  decide +kernel

theorem lpqOrder10Cert2819_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2819 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2819_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2819.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2819 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2819 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2819 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2819 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2819 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2819 lpqOrder10Cert2819_semantic_valid) s

theorem lpqOrder10Cert2819_real_primal_bound (x : Fin lpqOrder10Cert2819.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2819 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2819 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2819 lpqOrder10Cert2819_valid x h

def lpqOrder10Cert2820 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7936,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 7, 8, 0, 2, 1, 2, 4, 7, 7, 8, 3, 9, 0, 1, 3, 0, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 3, 7, 7, 8, 7, 8, 0, 1, 7, 0, 3, 8, 8, 8, 7, 8, 0, 1, 0, 8, 4, 7, 7, 8, 9, 9, 0, 1, 3, 4, 9],
  demands := [(2, 3), (5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (34, ((25 : ℚ) / (2 : ℚ))), (260, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2820_valid : lpqSparseCertificateCheck lpqOrder10Cert2820 = true := by
  decide +kernel

theorem lpqOrder10Cert2820_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2820 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2820_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2820.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2820 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2820 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2820 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2820 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2820 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2820 lpqOrder10Cert2820_semantic_valid) s

theorem lpqOrder10Cert2820_real_primal_bound (x : Fin lpqOrder10Cert2820.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2820 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2820 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2820 lpqOrder10Cert2820_valid x h

def lpqOrder10Cert2821 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7937,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 5, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 3, 5, 0, 4, 2, 4, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 6, 7, 8, 0, 1, 0, 1, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 3, 7, 6, 2, 8, 8, 0, 2, 1, 2, 3, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 7, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 6, 7, 8, 5, 1, 0, 1, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 3, 7, 7, 6, 7, 8, 0, 1, 7, 1, 3, 7, 8, 8, 8, 8, 0, 1, 1, 8, 3, 7, 7, 8, 9, 9, 0, 1, 3, 3, 9],
  demands := [(0, 2), (0, 4), (5, 6), (5, 8), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2821_valid : lpqSparseCertificateCheck lpqOrder10Cert2821 = true := by
  decide +kernel

theorem lpqOrder10Cert2821_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2821 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2821_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2821.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2821 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2821 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2821 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2821 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2821 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2821 lpqOrder10Cert2821_semantic_valid) s

theorem lpqOrder10Cert2821_real_primal_bound (x : Fin lpqOrder10Cert2821.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2821 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2821 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2821 lpqOrder10Cert2821_valid x h

def lpqOrder10Cert2822 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7938,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 7, 8, 7, 8, 0, 1, 0, 0, 3, 7, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 8, 8, 0, 2, 1, 2, 3, 7, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 8, 7, 8, 5, 1, 0, 0, 3, 7, 6, 6, 7, 8, 0, 6, 1, 1, 3, 7, 7, 8, 7, 8, 0, 1, 7, 0, 3, 8, 8, 8, 8, 8, 0, 1, 0, 8, 3, 7, 7, 8, 9, 9, 0, 1, 3, 3, 9],
  demands := [(5, 6), (5, 9), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2822_valid : lpqSparseCertificateCheck lpqOrder10Cert2822 = true := by
  decide +kernel

theorem lpqOrder10Cert2822_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2822 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2822_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2822.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2822 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2822 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2822 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2822 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2822 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2822 lpqOrder10Cert2822_semantic_valid) s

theorem lpqOrder10Cert2822_real_primal_bound (x : Fin lpqOrder10Cert2822.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2822 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2822 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2822 lpqOrder10Cert2822_valid x h

def lpqOrder10Cert2823 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7950,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 4, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 1, 6, 1, 8, 9, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 3, 7, 9, 7, 3, 8, 9, 0, 3, 2, 3, 6, 8, 8, 9, 4, 9, 1, 2, 4, 1, 6, 9, 8, 9, 8, 5, 1, 3, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 1, 7, 6, 7, 7, 8, 9, 0, 7, 2, 3, 6, 8, 8, 9, 8, 9, 1, 2, 8, 1, 6, 9, 8, 9, 8, 9, 1, 3, 1, 9],
  demands := [(0, 4), (0, 5), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (24, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2823_valid : lpqSparseCertificateCheck lpqOrder10Cert2823 = true := by
  decide +kernel

theorem lpqOrder10Cert2823_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2823 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2823_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2823.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2823 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2823 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2823 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2823 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2823 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2823 lpqOrder10Cert2823_semantic_valid) s

theorem lpqOrder10Cert2823_real_primal_bound (x : Fin lpqOrder10Cert2823.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2823 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2823 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2823 lpqOrder10Cert2823_valid x h

def lpqOrder10Cert2824 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7953,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 8, 9, 0, 3, 0, 0, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 9, 6, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 7, 8, 9, 0, 0, 8, 0, 9, 6, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 5), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ))), (20, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2824_valid : lpqSparseCertificateCheck lpqOrder10Cert2824 = true := by
  decide +kernel

theorem lpqOrder10Cert2824_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2824 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2824_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2824.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2824 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2824 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2824 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2824 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2824 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2824 lpqOrder10Cert2824_semantic_valid) s

theorem lpqOrder10Cert2824_real_primal_bound (x : Fin lpqOrder10Cert2824.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2824 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2824 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2824 lpqOrder10Cert2824_valid x h

def lpqOrder10Cert2825 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7954,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 4, 1, 1, 5, 3, 3, 2, 0, 2, 4, 2, 3, 1, 3, 1, 1, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 4, 7, 5, 1, 3, 3, 4, 2, 2, 4, 0, 5, 3, 3, 1, 1, 1, 3, 5, 7, 5, 0, 2, 6, 4, 4, 1, 1, 3, 5, 3, 2, 0, 4, 2, 2, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 2, 1, 1, 6, 1, 8, 7, 8, 0, 1, 2, 1, 1, 6, 8, 2, 7, 8, 0, 1, 2, 2, 2, 6, 8, 7, 3, 8, 0, 1, 3, 2, 2, 6, 8, 8, 7, 4, 0, 1, 2, 4, 4, 5, 6, 8, 7, 8, 5, 0, 2, 1, 1, 6, 6, 8, 7, 8, 0, 6, 2, 1, 1, 6, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 7, 8, 0, 1, 2, 8, 1, 6, 9, 9, 7, 9, 0, 1, 2, 1, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (3, 4), (5, 7), (5, 8), (5, 9), (6, 7)],
  weights := [25, 49, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(68, ((49 : ℚ) / (2 : ℚ))), (459, ((1 : ℚ) / (2 : ℚ))), (463, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2825_valid : lpqSparseCertificateCheck lpqOrder10Cert2825 = true := by
  decide +kernel

theorem lpqOrder10Cert2825_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2825 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2825_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2825.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2825 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2825 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2825 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2825 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2825 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2825 lpqOrder10Cert2825_semantic_valid) s

theorem lpqOrder10Cert2825_real_primal_bound (x : Fin lpqOrder10Cert2825.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2825 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2825 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2825 lpqOrder10Cert2825_valid x h

def lpqOrder10Cert2826 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7956,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 4, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 3, 8, 1, 6, 7, 9, 0, 1, 1, 1, 3, 8, 6, 2, 7, 9, 0, 2, 2, 2, 3, 8, 7, 7, 3, 9, 0, 1, 3, 3, 3, 8, 7, 7, 9, 4, 0, 1, 3, 3, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 3, 8, 6, 6, 7, 9, 0, 6, 1, 1, 3, 8, 7, 7, 7, 9, 0, 1, 7, 1, 3, 8, 8, 8, 8, 9, 0, 1, 1, 8, 3, 8, 7, 7, 9, 9, 0, 1, 3, 3, 9],
  demands := [(0, 4), (1, 4), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(231, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2826_valid : lpqSparseCertificateCheck lpqOrder10Cert2826 = true := by
  decide +kernel

theorem lpqOrder10Cert2826_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2826 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2826_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2826.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2826 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2826 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2826 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2826 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2826 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2826 lpqOrder10Cert2826_semantic_valid) s

theorem lpqOrder10Cert2826_real_primal_bound (x : Fin lpqOrder10Cert2826.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2826 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2826 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2826 lpqOrder10Cert2826_valid x h

def lpqOrder10Cert2827 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7958,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 4, 8, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 7, 8, 0, 2, 2, 2, 3, 8, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 4, 8, 6, 6, 7, 8, 0, 6, 1, 1, 3, 8, 7, 7, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 7, 8, 0, 1, 1, 8, 4, 8, 7, 7, 9, 9, 0, 1, 3, 4, 9],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2827_valid : lpqSparseCertificateCheck lpqOrder10Cert2827 = true := by
  decide +kernel

theorem lpqOrder10Cert2827_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2827 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2827_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2827.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2827 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2827 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2827 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2827 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2827 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2827 lpqOrder10Cert2827_semantic_valid) s

theorem lpqOrder10Cert2827_real_primal_bound (x : Fin lpqOrder10Cert2827.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2827 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2827 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2827 lpqOrder10Cert2827_valid x h

def lpqOrder10Cert2828 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7960,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 4, 5, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 7, 8, 0, 2, 2, 1, 3, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 6, 8, 4, 0, 1, 1, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 7, 8, 0, 6, 1, 1, 3, 8, 7, 7, 7, 8, 0, 1, 7, 1, 3, 8, 8, 6, 8, 8, 0, 1, 1, 8, 3, 8, 7, 7, 9, 9, 0, 1, 3, 3, 9],
  demands := [(0, 2), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (2 : ℚ))), (264, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2828_valid : lpqSparseCertificateCheck lpqOrder10Cert2828 = true := by
  decide +kernel

theorem lpqOrder10Cert2828_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2828 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2828_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2828.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2828 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2828 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2828 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2828 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2828 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2828 lpqOrder10Cert2828_semantic_valid) s

theorem lpqOrder10Cert2828_real_primal_bound (x : Fin lpqOrder10Cert2828.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2828 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2828 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2828 lpqOrder10Cert2828_valid x h

def lpqOrder10Cert2829 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7962,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 3, 8, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 7, 8, 0, 2, 2, 2, 3, 8, 7, 7, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 3, 8, 6, 6, 7, 8, 0, 6, 1, 1, 3, 8, 7, 7, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 8, 8, 0, 1, 1, 8, 3, 8, 7, 7, 9, 9, 0, 1, 3, 3, 9],
  demands := [(5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2829_valid : lpqSparseCertificateCheck lpqOrder10Cert2829 = true := by
  decide +kernel

theorem lpqOrder10Cert2829_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2829 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2829_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2829.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2829 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2829 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2829 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2829 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2829 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2829 lpqOrder10Cert2829_semantic_valid) s

theorem lpqOrder10Cert2829_real_primal_bound (x : Fin lpqOrder10Cert2829.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2829 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2829 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2829 lpqOrder10Cert2829_valid x h

def lpqOrder10Cert2830 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7969,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 4, 4, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 1, 3, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 9, 0, 2, 0, 0, 6, 1, 8, 8, 9, 9, 1, 2, 0, 0, 8, 6, 2, 7, 7, 9, 0, 2, 2, 4, 8, 6, 7, 3, 7, 9, 0, 3, 3, 4, 9, 6, 7, 7, 4, 9, 0, 4, 2, 4, 9, 6, 8, 8, 9, 5, 0, 4, 0, 5, 6, 6, 8, 8, 9, 9, 6, 2, 0, 0, 8, 6, 7, 7, 7, 9, 0, 7, 2, 4, 8, 6, 8, 8, 9, 9, 0, 2, 8, 0, 9, 6, 8, 8, 9, 9, 0, 4, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (33, ((25 : ℚ) / (2 : ℚ))), (49, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2830_valid : lpqSparseCertificateCheck lpqOrder10Cert2830 = true := by
  decide +kernel

theorem lpqOrder10Cert2830_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2830 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2830_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2830.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2830 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2830 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2830 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2830 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2830 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2830 lpqOrder10Cert2830_semantic_valid) s

theorem lpqOrder10Cert2830_real_primal_bound (x : Fin lpqOrder10Cert2830.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2830 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2830 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2830 lpqOrder10Cert2830_valid x h

def lpqOrder10Cert2831 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7971,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 3, 3, 3, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 0, 0, 6, 1, 7, 7, 8, 9, 1, 0, 0, 0, 7, 6, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 8, 9, 0, 3, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 7, 7, 9, 5, 0, 0, 0, 5, 6, 6, 7, 7, 8, 9, 6, 0, 0, 0, 7, 6, 7, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2831_valid : lpqSparseCertificateCheck lpqOrder10Cert2831 = true := by
  decide +kernel

theorem lpqOrder10Cert2831_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2831 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2831_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2831.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2831 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2831 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2831 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2831 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2831 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2831 lpqOrder10Cert2831_semantic_valid) s

theorem lpqOrder10Cert2831_real_primal_bound (x : Fin lpqOrder10Cert2831.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2831 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2831 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2831 lpqOrder10Cert2831_valid x h

end Erdos23
