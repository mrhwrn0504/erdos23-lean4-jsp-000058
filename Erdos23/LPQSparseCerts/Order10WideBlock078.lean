module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3744 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10791,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 7, 7, 8, 8, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 7, 5, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3744_valid : lpqSparseCertificateCheck lpqOrder10Cert3744 = true := by
  decide +kernel

theorem lpqOrder10Cert3744_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3744 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3744_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3744.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3744 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3744 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3744 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3744 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3744 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3744 lpqOrder10Cert3744_semantic_valid) s

theorem lpqOrder10Cert3744_real_primal_bound (x : Fin lpqOrder10Cert3744.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3744 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3744 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3744 lpqOrder10Cert3744_valid x h

def lpqOrder10Cert3745 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10792,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3745_valid : lpqSparseCertificateCheck lpqOrder10Cert3745 = true := by
  decide +kernel

theorem lpqOrder10Cert3745_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3745 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3745_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3745.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3745 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3745 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3745 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3745 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3745 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3745 lpqOrder10Cert3745_semantic_valid) s

theorem lpqOrder10Cert3745_real_primal_bound (x : Fin lpqOrder10Cert3745.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3745 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3745 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3745 lpqOrder10Cert3745_valid x h

def lpqOrder10Cert3746 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10793,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 0, 5, 5, 2, 8, 7, 2, 0, 2, 2, 2, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3746_valid : lpqSparseCertificateCheck lpqOrder10Cert3746 = true := by
  decide +kernel

theorem lpqOrder10Cert3746_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3746 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3746_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3746.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3746 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3746 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3746 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3746 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3746 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3746 lpqOrder10Cert3746_semantic_valid) s

theorem lpqOrder10Cert3746_real_primal_bound (x : Fin lpqOrder10Cert3746.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3746 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3746 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3746 lpqOrder10Cert3746_valid x h

def lpqOrder10Cert3747 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10794,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 1, 5, 5, 2, 8, 7, 2, 0, 2, 2, 2, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3747_valid : lpqSparseCertificateCheck lpqOrder10Cert3747 = true := by
  decide +kernel

theorem lpqOrder10Cert3747_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3747 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3747_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3747.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3747 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3747 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3747 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3747 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3747 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3747 lpqOrder10Cert3747_semantic_valid) s

theorem lpqOrder10Cert3747_real_primal_bound (x : Fin lpqOrder10Cert3747.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3747 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3747 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3747 lpqOrder10Cert3747_valid x h

def lpqOrder10Cert3748 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10795,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 1, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 1, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 6, 0, 2, 2, 2, 2, 6, 7, 6, 3, 6, 0, 3, 3, 3, 0, 6, 7, 6, 6, 4, 0, 4, 4, 0, 4, 5, 5, 6, 6, 6, 5, 0, 1, 0, 0, 6, 5, 6, 6, 6, 0, 6, 2, 0, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 8, 8, 8, 8, 6, 0, 0, 1, 8, 0, 9, 9, 9, 6, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3748_valid : lpqSparseCertificateCheck lpqOrder10Cert3748 = true := by
  decide +kernel

theorem lpqOrder10Cert3748_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3748 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3748_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3748.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3748 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3748 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3748 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3748 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3748 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3748 lpqOrder10Cert3748_semantic_valid) s

theorem lpqOrder10Cert3748_real_primal_bound (x : Fin lpqOrder10Cert3748.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3748 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3748 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3748 lpqOrder10Cert3748_valid x h

def lpqOrder10Cert3749 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10796,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 1, 0, 5, 1, 5, 6, 8, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 0, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 1, 0, 6, 6, 5, 6, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 6, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3749_valid : lpqSparseCertificateCheck lpqOrder10Cert3749 = true := by
  decide +kernel

theorem lpqOrder10Cert3749_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3749 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3749_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3749.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3749 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3749 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3749 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3749 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3749 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3749 lpqOrder10Cert3749_semantic_valid) s

theorem lpqOrder10Cert3749_real_primal_bound (x : Fin lpqOrder10Cert3749.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3749 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3749 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3749 lpqOrder10Cert3749_valid x h

def lpqOrder10Cert3750 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10797,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 1, 0, 5, 1, 5, 6, 8, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 1, 0, 6, 6, 5, 6, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3750_valid : lpqSparseCertificateCheck lpqOrder10Cert3750 = true := by
  decide +kernel

theorem lpqOrder10Cert3750_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3750 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3750_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3750.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3750 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3750 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3750 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3750 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3750 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3750 lpqOrder10Cert3750_semantic_valid) s

theorem lpqOrder10Cert3750_real_primal_bound (x : Fin lpqOrder10Cert3750.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3750 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3750 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3750 lpqOrder10Cert3750_valid x h

def lpqOrder10Cert3751 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10798,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 0, 0, 0, 0, 0, 6, 1, 6, 6, 7, 0, 1, 1, 1, 1, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 6, 6, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3751_valid : lpqSparseCertificateCheck lpqOrder10Cert3751 = true := by
  decide +kernel

theorem lpqOrder10Cert3751_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3751 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3751_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3751.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3751 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3751 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3751 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3751 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3751 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3751 lpqOrder10Cert3751_semantic_valid) s

theorem lpqOrder10Cert3751_real_primal_bound (x : Fin lpqOrder10Cert3751.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3751 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3751 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3751 lpqOrder10Cert3751_valid x h

def lpqOrder10Cert3752 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10799,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 7, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3752_valid : lpqSparseCertificateCheck lpqOrder10Cert3752 = true := by
  decide +kernel

theorem lpqOrder10Cert3752_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3752 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3752_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3752.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3752 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3752 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3752 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3752 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3752 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3752 lpqOrder10Cert3752_semantic_valid) s

theorem lpqOrder10Cert3752_real_primal_bound (x : Fin lpqOrder10Cert3752.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3752 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3752 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3752 lpqOrder10Cert3752_valid x h

def lpqOrder10Cert3753 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10800,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 6, 6, 7, 1, 1, 1, 1, 1, 6, 6, 2, 6, 7, 0, 2, 2, 2, 2, 6, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3753_valid : lpqSparseCertificateCheck lpqOrder10Cert3753 = true := by
  decide +kernel

theorem lpqOrder10Cert3753_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3753 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3753_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3753.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3753 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3753 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3753 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3753 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3753 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3753 lpqOrder10Cert3753_semantic_valid) s

theorem lpqOrder10Cert3753_real_primal_bound (x : Fin lpqOrder10Cert3753.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3753 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3753 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3753 lpqOrder10Cert3753_valid x h

def lpqOrder10Cert3754 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10801,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3754_valid : lpqSparseCertificateCheck lpqOrder10Cert3754 = true := by
  decide +kernel

theorem lpqOrder10Cert3754_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3754 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3754_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3754.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3754 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3754 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3754 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3754 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3754 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3754 lpqOrder10Cert3754_semantic_valid) s

theorem lpqOrder10Cert3754_real_primal_bound (x : Fin lpqOrder10Cert3754.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3754 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3754 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3754 lpqOrder10Cert3754_valid x h

def lpqOrder10Cert3755 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10802,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 1, 5, 5, 2, 6, 7, 2, 2, 2, 2, 2, 6, 6, 6, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 6, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3755_valid : lpqSparseCertificateCheck lpqOrder10Cert3755 = true := by
  decide +kernel

theorem lpqOrder10Cert3755_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3755 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3755_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3755.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3755 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3755 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3755 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3755 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3755 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3755 lpqOrder10Cert3755_semantic_valid) s

theorem lpqOrder10Cert3755_real_primal_bound (x : Fin lpqOrder10Cert3755.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3755 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3755 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3755 lpqOrder10Cert3755_valid x h

def lpqOrder10Cert3756 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10803,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 2, 5, 1, 6, 8, 8, 1, 1, 0, 1, 2, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 2, 6, 6, 6, 7, 7, 0, 6, 0, 1, 2, 7, 5, 7, 7, 7, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 6, 6, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3756_valid : lpqSparseCertificateCheck lpqOrder10Cert3756 = true := by
  decide +kernel

theorem lpqOrder10Cert3756_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3756 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3756_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3756.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3756 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3756 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3756 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3756 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3756 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3756 lpqOrder10Cert3756_semantic_valid) s

theorem lpqOrder10Cert3756_real_primal_bound (x : Fin lpqOrder10Cert3756.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3756 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3756 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3756 lpqOrder10Cert3756_valid x h

def lpqOrder10Cert3757 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10804,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 4, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 2, 5, 1, 7, 7, 8, 1, 2, 1, 1, 2, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 2, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 2, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 2, 8, 8, 8, 7, 8, 0, 2, 0, 8, 2, 7, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3757_valid : lpqSparseCertificateCheck lpqOrder10Cert3757 = true := by
  decide +kernel

theorem lpqOrder10Cert3757_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3757 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3757_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3757.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3757 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3757 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3757 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3757 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3757 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3757 lpqOrder10Cert3757_semantic_valid) s

theorem lpqOrder10Cert3757_real_primal_bound (x : Fin lpqOrder10Cert3757.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3757 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3757 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3757 lpqOrder10Cert3757_valid x h

def lpqOrder10Cert3758 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10805,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 1, 5, 1, 5, 8, 8, 1, 0, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 2, 2, 1, 6, 8, 8, 3, 6, 0, 3, 0, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 1, 6, 5, 5, 6, 6, 0, 6, 0, 3, 3, 7, 7, 7, 6, 6, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 5, 9, 5, 9, 9, 1, 3, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3758_valid : lpqSparseCertificateCheck lpqOrder10Cert3758 = true := by
  decide +kernel

theorem lpqOrder10Cert3758_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3758 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3758_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3758.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3758 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3758 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3758 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3758 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3758 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3758 lpqOrder10Cert3758_semantic_valid) s

theorem lpqOrder10Cert3758_real_primal_bound (x : Fin lpqOrder10Cert3758.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3758 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3758 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3758 lpqOrder10Cert3758_valid x h

def lpqOrder10Cert3759 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10806,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 1, 5, 1, 5, 8, 8, 1, 0, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 2, 2, 1, 6, 8, 8, 3, 6, 0, 3, 0, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 1, 6, 5, 5, 6, 6, 0, 6, 0, 0, 3, 7, 7, 7, 6, 6, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 5, 9, 9, 1, 3, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3759_valid : lpqSparseCertificateCheck lpqOrder10Cert3759 = true := by
  decide +kernel

theorem lpqOrder10Cert3759_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3759 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3759_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3759.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3759 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3759 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3759 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3759 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3759 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3759 lpqOrder10Cert3759_semantic_valid) s

theorem lpqOrder10Cert3759_real_primal_bound (x : Fin lpqOrder10Cert3759.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3759 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3759 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3759 lpqOrder10Cert3759_valid x h

def lpqOrder10Cert3760 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10808,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 4, 1, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 1, 3, 1, 2, 2, 2, 4, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 0, 6, 6, 2, 6, 9, 9, 2, 0, 2, 2, 6, 6, 6, 3, 7, 7, 3, 0, 3, 0, 7, 7, 9, 6, 4, 7, 0, 4, 0, 4, 7, 7, 9, 6, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 7, 7, 0, 0, 8, 0, 9, 6, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3760_valid : lpqSparseCertificateCheck lpqOrder10Cert3760 = true := by
  decide +kernel

theorem lpqOrder10Cert3760_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3760 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3760_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3760.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3760 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3760 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3760 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3760 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3760 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3760 lpqOrder10Cert3760_semantic_valid) s

theorem lpqOrder10Cert3760_real_primal_bound (x : Fin lpqOrder10Cert3760.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3760 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3760 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3760 lpqOrder10Cert3760_valid x h

def lpqOrder10Cert3761 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10809,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 0, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3761_valid : lpqSparseCertificateCheck lpqOrder10Cert3761 = true := by
  decide +kernel

theorem lpqOrder10Cert3761_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3761 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3761_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3761.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3761 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3761 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3761 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3761 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3761 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3761 lpqOrder10Cert3761_semantic_valid) s

theorem lpqOrder10Cert3761_real_primal_bound (x : Fin lpqOrder10Cert3761.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3761 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3761 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3761 lpqOrder10Cert3761_valid x h

def lpqOrder10Cert3762 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10810,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 8, 8, 1, 0, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 2, 2, 0, 6, 8, 8, 3, 6, 0, 3, 0, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 5, 5, 6, 6, 0, 6, 0, 3, 0, 7, 7, 7, 6, 6, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 9, 9, 5, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3762_valid : lpqSparseCertificateCheck lpqOrder10Cert3762 = true := by
  decide +kernel

theorem lpqOrder10Cert3762_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3762 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3762_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3762.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3762 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3762 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3762 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3762 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3762 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3762 lpqOrder10Cert3762_semantic_valid) s

theorem lpqOrder10Cert3762_real_primal_bound (x : Fin lpqOrder10Cert3762.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3762 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3762 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3762 lpqOrder10Cert3762_valid x h

def lpqOrder10Cert3763 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10811,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 1, 5, 1, 5, 8, 8, 1, 0, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 2, 2, 2, 6, 8, 8, 3, 6, 0, 3, 0, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 1, 6, 5, 5, 6, 6, 0, 6, 0, 3, 3, 7, 7, 7, 6, 6, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 5, 9, 9, 9, 9, 1, 3, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3763_valid : lpqSparseCertificateCheck lpqOrder10Cert3763 = true := by
  decide +kernel

theorem lpqOrder10Cert3763_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3763 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3763_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3763.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3763 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3763 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3763 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3763 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3763 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3763 lpqOrder10Cert3763_semantic_valid) s

theorem lpqOrder10Cert3763_real_primal_bound (x : Fin lpqOrder10Cert3763.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3763 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3763 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3763 lpqOrder10Cert3763_valid x h

def lpqOrder10Cert3764 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10812,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 7, 7, 0, 0, 0, 0, 2, 5, 1, 5, 7, 7, 1, 1, 1, 1, 2, 5, 5, 2, 8, 8, 2, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 7, 7, 5, 0, 0, 0, 2, 6, 6, 6, 7, 7, 0, 6, 0, 0, 2, 7, 7, 5, 7, 7, 0, 0, 7, 0, 3, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 5, 5, 9, 9, 9, 2, 2, 3, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3764_valid : lpqSparseCertificateCheck lpqOrder10Cert3764 = true := by
  decide +kernel

theorem lpqOrder10Cert3764_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3764 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3764_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3764.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3764 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3764 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3764 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3764 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3764 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3764 lpqOrder10Cert3764_semantic_valid) s

theorem lpqOrder10Cert3764_real_primal_bound (x : Fin lpqOrder10Cert3764.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3764 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3764 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3764 lpqOrder10Cert3764_valid x h

def lpqOrder10Cert3765 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10814,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 1, 0, 1, 5, 1, 7, 9, 7, 1, 0, 1, 0, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 9, 6, 3, 8, 0, 3, 2, 3, 3, 8, 7, 7, 8, 4, 1, 2, 4, 4, 4, 5, 5, 6, 6, 8, 5, 0, 1, 0, 1, 6, 5, 6, 6, 8, 0, 6, 2, 0, 2, 5, 7, 7, 9, 7, 1, 2, 7, 2, 1, 8, 5, 8, 8, 8, 0, 0, 2, 8, 2, 5, 9, 9, 9, 9, 1, 2, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3765_valid : lpqSparseCertificateCheck lpqOrder10Cert3765 = true := by
  decide +kernel

theorem lpqOrder10Cert3765_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3765 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3765_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3765.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3765 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3765 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3765 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3765 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3765 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3765 lpqOrder10Cert3765_semantic_valid) s

theorem lpqOrder10Cert3765_real_primal_bound (x : Fin lpqOrder10Cert3765.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3765 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3765 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3765 lpqOrder10Cert3765_valid x h

def lpqOrder10Cert3766 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10815,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 2, 5, 1, 7, 8, 7, 1, 0, 1, 1, 2, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 2, 6, 5, 6, 6, 7, 0, 6, 0, 2, 2, 7, 7, 7, 6, 7, 0, 0, 7, 1, 2, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 6, 7, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3766_valid : lpqSparseCertificateCheck lpqOrder10Cert3766 = true := by
  decide +kernel

theorem lpqOrder10Cert3766_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3766 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3766_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3766.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3766 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3766 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3766 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3766 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3766 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3766 lpqOrder10Cert3766_semantic_valid) s

theorem lpqOrder10Cert3766_real_primal_bound (x : Fin lpqOrder10Cert3766.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3766 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3766 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3766 lpqOrder10Cert3766_valid x h

def lpqOrder10Cert3767 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10816,
  edges := [(0, 4), (0, 5), (0, 7), (1, 4), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 2, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 3, 3, 0],
  parents := [0, 4, 5, 7, 0, 0, 1, 0, 1, 4, 4, 1, 8, 6, 1, 0, 1, 0, 1, 4, 5, 8, 2, 7, 0, 2, 9, 2, 2, 5, 7, 6, 7, 3, 1, 9, 3, 3, 3, 6, 4, 4, 5, 7, 4, 0, 1, 0, 1, 4, 5, 4, 5, 7, 0, 5, 9, 0, 2, 5, 4, 6, 8, 6, 1, 9, 6, 3, 1, 6, 7, 4, 7, 7, 0, 0, 3, 7, 2, 4, 4, 8, 8, 8, 1, 2, 1, 2, 8, 4, 4, 4, 5, 6, 9, 9, 9, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3767_valid : lpqSparseCertificateCheck lpqOrder10Cert3767 = true := by
  decide +kernel

theorem lpqOrder10Cert3767_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3767 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3767_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3767.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3767 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3767 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3767 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3767 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3767 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3767 lpqOrder10Cert3767_semantic_valid) s

theorem lpqOrder10Cert3767_real_primal_bound (x : Fin lpqOrder10Cert3767.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3767 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3767 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3767 lpqOrder10Cert3767_valid x h

def lpqOrder10Cert3768 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10817,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 1, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 7, 8, 3, 6, 0, 3, 3, 3, 4, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 1, 6, 5, 5, 6, 6, 0, 6, 0, 3, 4, 7, 7, 5, 7, 6, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 5, 9, 9, 7, 9, 1, 4, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3768_valid : lpqSparseCertificateCheck lpqOrder10Cert3768 = true := by
  decide +kernel

theorem lpqOrder10Cert3768_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3768 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3768_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3768.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3768 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3768 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3768 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3768 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3768 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3768 lpqOrder10Cert3768_semantic_valid) s

theorem lpqOrder10Cert3768_real_primal_bound (x : Fin lpqOrder10Cert3768.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3768 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3768 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3768 lpqOrder10Cert3768_valid x h

def lpqOrder10Cert3769 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10818,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 1, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 7, 8, 3, 6, 0, 3, 3, 3, 4, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 1, 6, 5, 5, 6, 6, 0, 6, 0, 0, 4, 7, 7, 5, 7, 6, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 7, 9, 1, 4, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3769_valid : lpqSparseCertificateCheck lpqOrder10Cert3769 = true := by
  decide +kernel

theorem lpqOrder10Cert3769_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3769 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3769_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3769.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3769 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3769 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3769 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3769 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3769 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3769 lpqOrder10Cert3769_semantic_valid) s

theorem lpqOrder10Cert3769_real_primal_bound (x : Fin lpqOrder10Cert3769.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3769 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3769 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3769 lpqOrder10Cert3769_valid x h

def lpqOrder10Cert3770 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10819,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 2, 1, 3, 3, 1, 2, 2, 2, 4, 0, 2, 3, 1, 1, 3, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 0, 6, 6, 2, 6, 8, 9, 2, 0, 2, 2, 6, 6, 6, 3, 7, 9, 3, 0, 0, 3, 7, 7, 8, 6, 4, 7, 0, 4, 4, 0, 7, 7, 9, 9, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 6, 8, 7, 0, 0, 8, 0, 9, 6, 9, 9, 7, 9, 0, 0, 0, 9],
  demands := [(3, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3770_valid : lpqSparseCertificateCheck lpqOrder10Cert3770 = true := by
  decide +kernel

theorem lpqOrder10Cert3770_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3770 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3770_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3770.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3770 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3770 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3770 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3770 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3770 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3770 lpqOrder10Cert3770_semantic_valid) s

theorem lpqOrder10Cert3770_real_primal_bound (x : Fin lpqOrder10Cert3770.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3770 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3770 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3770 lpqOrder10Cert3770_valid x h

def lpqOrder10Cert3771 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10820,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 7, 8, 7, 1, 0, 1, 1, 0, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 7, 7, 6, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3771_valid : lpqSparseCertificateCheck lpqOrder10Cert3771 = true := by
  decide +kernel

theorem lpqOrder10Cert3771_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3771 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3771_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3771.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3771 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3771 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3771 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3771 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3771 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3771 lpqOrder10Cert3771_semantic_valid) s

theorem lpqOrder10Cert3771_real_primal_bound (x : Fin lpqOrder10Cert3771.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3771 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3771 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3771 lpqOrder10Cert3771_valid x h

def lpqOrder10Cert3772 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10821,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 1, 0, 5, 1, 5, 6, 8, 1, 1, 0, 1, 0, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 0, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 1, 0, 6, 6, 5, 6, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 9, 5, 9, 6, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3772_valid : lpqSparseCertificateCheck lpqOrder10Cert3772 = true := by
  decide +kernel

theorem lpqOrder10Cert3772_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3772 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3772_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3772.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3772 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3772 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3772 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3772 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3772 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3772 lpqOrder10Cert3772_semantic_valid) s

theorem lpqOrder10Cert3772_real_primal_bound (x : Fin lpqOrder10Cert3772.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3772 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3772 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3772 lpqOrder10Cert3772_valid x h

def lpqOrder10Cert3773 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10822,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 1, 5, 1, 5, 6, 8, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 1, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 1, 6, 6, 5, 6, 7, 0, 6, 0, 0, 1, 7, 5, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 9, 6, 9, 1, 1, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3773_valid : lpqSparseCertificateCheck lpqOrder10Cert3773 = true := by
  decide +kernel

theorem lpqOrder10Cert3773_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3773 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3773_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3773.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3773 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3773 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3773 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3773 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3773 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3773 lpqOrder10Cert3773_semantic_valid) s

theorem lpqOrder10Cert3773_real_primal_bound (x : Fin lpqOrder10Cert3773.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3773 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3773 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3773 lpqOrder10Cert3773_valid x h

def lpqOrder10Cert3774 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10823,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 6, 0, 1, 1, 1, 1, 7, 6, 2, 6, 6, 0, 2, 2, 2, 2, 7, 6, 6, 3, 6, 0, 3, 3, 1, 3, 8, 6, 6, 6, 4, 0, 4, 1, 4, 4, 5, 7, 7, 7, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 6, 0, 6, 1, 1, 1, 7, 7, 7, 7, 8, 0, 1, 7, 0, 1, 8, 8, 8, 7, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3774_valid : lpqSparseCertificateCheck lpqOrder10Cert3774 = true := by
  decide +kernel

theorem lpqOrder10Cert3774_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3774 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3774_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3774.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3774 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3774 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3774 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3774 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3774 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3774 lpqOrder10Cert3774_semantic_valid) s

theorem lpqOrder10Cert3774_real_primal_bound (x : Fin lpqOrder10Cert3774.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3774 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3774 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3774 lpqOrder10Cert3774_valid x h

def lpqOrder10Cert3775 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10824,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 1, 5, 1, 7, 8, 7, 1, 0, 1, 1, 1, 6, 7, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 1, 6, 5, 6, 6, 7, 0, 6, 0, 2, 2, 7, 7, 7, 6, 7, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3775_valid : lpqSparseCertificateCheck lpqOrder10Cert3775 = true := by
  decide +kernel

theorem lpqOrder10Cert3775_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3775 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3775_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3775.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3775 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3775 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3775 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3775 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3775 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3775 lpqOrder10Cert3775_semantic_valid) s

theorem lpqOrder10Cert3775_real_primal_bound (x : Fin lpqOrder10Cert3775.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3775 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3775 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3775 lpqOrder10Cert3775_valid x h

def lpqOrder10Cert3776 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10825,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 0, 5, 1, 7, 7, 8, 1, 2, 1, 1, 0, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 2, 3, 8, 8, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 0, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 0, 8, 8, 8, 7, 8, 0, 2, 0, 8, 0, 9, 5, 9, 9, 9, 0, 2, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3776_valid : lpqSparseCertificateCheck lpqOrder10Cert3776 = true := by
  decide +kernel

theorem lpqOrder10Cert3776_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3776 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3776_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3776.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3776 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3776 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3776 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3776 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3776 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3776 lpqOrder10Cert3776_semantic_valid) s

theorem lpqOrder10Cert3776_real_primal_bound (x : Fin lpqOrder10Cert3776.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3776 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3776 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3776 lpqOrder10Cert3776_valid x h

def lpqOrder10Cert3777 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10826,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 8, 0, 0, 0, 0, 2, 5, 1, 5, 6, 8, 1, 1, 1, 1, 2, 5, 5, 2, 7, 8, 2, 0, 2, 2, 2, 6, 6, 7, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 5, 6, 8, 5, 0, 0, 0, 2, 6, 6, 5, 6, 8, 0, 6, 0, 0, 3, 7, 7, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 5, 5, 9, 9, 9, 2, 3, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3777_valid : lpqSparseCertificateCheck lpqOrder10Cert3777 = true := by
  decide +kernel

theorem lpqOrder10Cert3777_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3777 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3777_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3777.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3777 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3777 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3777 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3777 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3777 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3777 lpqOrder10Cert3777_semantic_valid) s

theorem lpqOrder10Cert3777_real_primal_bound (x : Fin lpqOrder10Cert3777.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3777 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3777 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3777 lpqOrder10Cert3777_valid x h

def lpqOrder10Cert3778 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10827,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 1, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 1, 6, 5, 6, 6, 7, 0, 6, 0, 2, 2, 7, 5, 7, 7, 7, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 5, 9, 9, 9, 9, 1, 2, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3778_valid : lpqSparseCertificateCheck lpqOrder10Cert3778 = true := by
  decide +kernel

theorem lpqOrder10Cert3778_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3778 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3778_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3778.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3778 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3778 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3778 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3778 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3778 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3778 lpqOrder10Cert3778_semantic_valid) s

theorem lpqOrder10Cert3778_real_primal_bound (x : Fin lpqOrder10Cert3778.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3778 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3778 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3778 lpqOrder10Cert3778_valid x h

def lpqOrder10Cert3779 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10828,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 1, 0, 0, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 7, 8, 2, 0, 2, 2, 0, 6, 7, 7, 3, 6, 0, 3, 3, 0, 3, 6, 8, 8, 6, 4, 0, 4, 3, 4, 4, 5, 5, 5, 6, 6, 5, 0, 1, 0, 0, 6, 5, 5, 6, 6, 0, 6, 3, 0, 0, 5, 7, 7, 7, 8, 1, 3, 7, 1, 1, 8, 8, 8, 6, 8, 0, 0, 1, 8, 0, 9, 9, 5, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3779_valid : lpqSparseCertificateCheck lpqOrder10Cert3779 = true := by
  decide +kernel

theorem lpqOrder10Cert3779_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3779 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3779_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3779.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3779 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3779 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3779 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3779 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3779 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3779 lpqOrder10Cert3779_semantic_valid) s

theorem lpqOrder10Cert3779_real_primal_bound (x : Fin lpqOrder10Cert3779.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3779 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3779 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3779 lpqOrder10Cert3779_valid x h

def lpqOrder10Cert3780 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10829,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 1, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 7, 8, 3, 6, 0, 3, 3, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 1, 6, 5, 5, 6, 6, 0, 6, 0, 3, 3, 7, 7, 5, 7, 6, 0, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 5, 9, 9, 9, 9, 1, 3, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3780_valid : lpqSparseCertificateCheck lpqOrder10Cert3780 = true := by
  decide +kernel

theorem lpqOrder10Cert3780_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3780 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3780_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3780.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3780 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3780 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3780 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3780 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3780 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3780 lpqOrder10Cert3780_semantic_valid) s

theorem lpqOrder10Cert3780_real_primal_bound (x : Fin lpqOrder10Cert3780.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3780 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3780 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3780 lpqOrder10Cert3780_valid x h

def lpqOrder10Cert3781 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10830,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 2, 5, 1, 5, 6, 7, 1, 1, 1, 1, 2, 5, 5, 2, 8, 7, 2, 0, 2, 2, 2, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 2, 6, 6, 5, 6, 7, 0, 6, 0, 0, 3, 7, 7, 7, 6, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 5, 5, 9, 9, 9, 2, 3, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3781_valid : lpqSparseCertificateCheck lpqOrder10Cert3781 = true := by
  decide +kernel

theorem lpqOrder10Cert3781_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3781 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3781_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3781.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3781 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3781 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3781 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3781 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3781 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3781 lpqOrder10Cert3781_semantic_valid) s

theorem lpqOrder10Cert3781_real_primal_bound (x : Fin lpqOrder10Cert3781.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3781 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3781 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3781 lpqOrder10Cert3781_valid x h

def lpqOrder10Cert3782 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10831,
  edges := [(0, 5), (0, 7), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 2, 3, 3, 1, 1, 1, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 2, 0, 0, 1, 5, 1, 7, 7, 9, 1, 2, 1, 0, 1, 7, 7, 2, 6, 6, 0, 2, 2, 2, 2, 7, 7, 6, 3, 6, 0, 3, 3, 3, 3, 8, 9, 6, 6, 4, 0, 4, 2, 4, 4, 5, 5, 7, 7, 8, 5, 2, 0, 0, 1, 7, 7, 6, 6, 6, 0, 6, 2, 2, 2, 7, 7, 7, 7, 8, 0, 2, 7, 0, 1, 8, 5, 8, 8, 8, 0, 2, 0, 8, 2, 5, 9, 9, 9, 9, 1, 2, 1, 2, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3782_valid : lpqSparseCertificateCheck lpqOrder10Cert3782 = true := by
  decide +kernel

theorem lpqOrder10Cert3782_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3782 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3782_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3782.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3782 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3782 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3782 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3782 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3782 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3782 lpqOrder10Cert3782_semantic_valid) s

theorem lpqOrder10Cert3782_real_primal_bound (x : Fin lpqOrder10Cert3782.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3782 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3782 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3782 lpqOrder10Cert3782_valid x h

def lpqOrder10Cert3783 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10832,
  edges := [(0, 5), (0, 6), (0, 7), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 1, 2, 5, 1, 5, 6, 8, 1, 1, 0, 1, 2, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 1, 2, 6, 6, 5, 6, 7, 0, 6, 0, 1, 3, 7, 5, 7, 7, 7, 0, 0, 7, 2, 2, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 5, 5, 9, 9, 9, 2, 3, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3783_valid : lpqSparseCertificateCheck lpqOrder10Cert3783 = true := by
  decide +kernel

theorem lpqOrder10Cert3783_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3783 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3783_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3783.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3783 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3783 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3783 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3783 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3783 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3783 lpqOrder10Cert3783_semantic_valid) s

theorem lpqOrder10Cert3783_real_primal_bound (x : Fin lpqOrder10Cert3783.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3783 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3783 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3783 lpqOrder10Cert3783_valid x h

def lpqOrder10Cert3784 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10833,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 2, 5, 1, 5, 6, 8, 1, 1, 0, 1, 2, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 2, 6, 6, 5, 6, 7, 0, 6, 0, 0, 3, 7, 5, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 5, 5, 9, 9, 9, 2, 3, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3784_valid : lpqSparseCertificateCheck lpqOrder10Cert3784 = true := by
  decide +kernel

theorem lpqOrder10Cert3784_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3784 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3784_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3784.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3784 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3784 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3784 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3784 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3784 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3784 lpqOrder10Cert3784_semantic_valid) s

theorem lpqOrder10Cert3784_real_primal_bound (x : Fin lpqOrder10Cert3784.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3784 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3784 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3784 lpqOrder10Cert3784_valid x h

def lpqOrder10Cert3785 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10834,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 2, 5, 1, 5, 6, 7, 1, 1, 1, 1, 2, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 2, 6, 6, 5, 6, 7, 0, 6, 0, 0, 3, 7, 7, 7, 7, 7, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 5, 5, 9, 9, 9, 2, 3, 2, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3785_valid : lpqSparseCertificateCheck lpqOrder10Cert3785 = true := by
  decide +kernel

theorem lpqOrder10Cert3785_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3785 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3785_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3785.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3785 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3785 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3785 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3785 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3785 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3785 lpqOrder10Cert3785_semantic_valid) s

theorem lpqOrder10Cert3785_real_primal_bound (x : Fin lpqOrder10Cert3785.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3785 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3785 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3785 lpqOrder10Cert3785_valid x h

def lpqOrder10Cert3786 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10835,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 8, 1, 1, 0, 1, 0, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3786_valid : lpqSparseCertificateCheck lpqOrder10Cert3786 = true := by
  decide +kernel

theorem lpqOrder10Cert3786_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3786 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3786_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3786.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3786 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3786 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3786 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3786 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3786 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3786 lpqOrder10Cert3786_semantic_valid) s

theorem lpqOrder10Cert3786_real_primal_bound (x : Fin lpqOrder10Cert3786.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3786 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3786 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3786 lpqOrder10Cert3786_valid x h

def lpqOrder10Cert3787 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10836,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 7, 8, 2, 0, 2, 2, 0, 6, 7, 7, 3, 6, 0, 3, 3, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 5, 5, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 7, 6, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 5, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3787_valid : lpqSparseCertificateCheck lpqOrder10Cert3787 = true := by
  decide +kernel

theorem lpqOrder10Cert3787_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3787 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3787_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3787.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3787 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3787 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3787 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3787 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3787 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3787 lpqOrder10Cert3787_semantic_valid) s

theorem lpqOrder10Cert3787_real_primal_bound (x : Fin lpqOrder10Cert3787.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3787 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3787 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3787 lpqOrder10Cert3787_valid x h

def lpqOrder10Cert3788 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10837,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 6, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 6, 0, 2, 2, 2, 2, 6, 8, 6, 3, 6, 0, 3, 3, 3, 3, 6, 8, 6, 6, 4, 0, 4, 4, 4, 0, 5, 5, 6, 6, 6, 5, 0, 0, 1, 0, 6, 5, 6, 6, 6, 0, 6, 0, 2, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 9, 9, 6, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3788_valid : lpqSparseCertificateCheck lpqOrder10Cert3788 = true := by
  decide +kernel

theorem lpqOrder10Cert3788_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3788 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3788_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3788.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3788 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3788 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3788 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3788 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3788 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3788 lpqOrder10Cert3788_semantic_valid) s

theorem lpqOrder10Cert3788_real_primal_bound (x : Fin lpqOrder10Cert3788.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3788 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3788 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3788 lpqOrder10Cert3788_valid x h

def lpqOrder10Cert3789 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10838,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 1, 0, 5, 1, 5, 6, 8, 1, 1, 0, 1, 0, 5, 5, 2, 7, 7, 2, 0, 2, 2, 2, 6, 6, 7, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 1, 0, 6, 6, 5, 6, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3789_valid : lpqSparseCertificateCheck lpqOrder10Cert3789 = true := by
  decide +kernel

theorem lpqOrder10Cert3789_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3789 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3789_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3789.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3789 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3789 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3789 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3789 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3789 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3789 lpqOrder10Cert3789_semantic_valid) s

theorem lpqOrder10Cert3789_real_primal_bound (x : Fin lpqOrder10Cert3789.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3789 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3789 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3789 lpqOrder10Cert3789_valid x h

def lpqOrder10Cert3790 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10839,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 7, 8, 2, 0, 2, 2, 0, 6, 7, 7, 3, 6, 0, 3, 3, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 5, 5, 6, 6, 0, 6, 0, 3, 0, 7, 7, 7, 7, 6, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 9, 9, 5, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3790_valid : lpqSparseCertificateCheck lpqOrder10Cert3790 = true := by
  decide +kernel

theorem lpqOrder10Cert3790_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3790 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3790_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3790.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3790 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3790 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3790 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3790 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3790 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3790 lpqOrder10Cert3790_semantic_valid) s

theorem lpqOrder10Cert3790_real_primal_bound (x : Fin lpqOrder10Cert3790.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3790 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3790 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3790 lpqOrder10Cert3790_valid x h

def lpqOrder10Cert3791 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 10840,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 7, 8, 1, 0, 1, 1, 1, 5, 5, 2, 7, 8, 2, 0, 2, 2, 2, 6, 7, 7, 3, 6, 0, 3, 3, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 5, 5, 6, 6, 0, 6, 0, 3, 0, 7, 7, 7, 7, 6, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 3, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3791_valid : lpqSparseCertificateCheck lpqOrder10Cert3791 = true := by
  decide +kernel

theorem lpqOrder10Cert3791_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3791 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3791_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3791.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3791 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3791 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3791 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3791 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3791 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3791 lpqOrder10Cert3791_semantic_valid) s

theorem lpqOrder10Cert3791_real_primal_bound (x : Fin lpqOrder10Cert3791.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3791 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3791 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3791 lpqOrder10Cert3791_valid x h

end Erdos23
