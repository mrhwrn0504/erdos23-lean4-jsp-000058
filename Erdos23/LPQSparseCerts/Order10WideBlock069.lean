module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3312 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9752,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 0, 0, 0, 6, 1, 6, 8, 8, 9, 1, 1, 1, 1, 6, 6, 2, 8, 8, 9, 2, 2, 0, 0, 8, 8, 6, 3, 8, 9, 0, 0, 3, 3, 8, 8, 6, 8, 4, 9, 0, 0, 4, 0, 9, 9, 6, 9, 8, 5, 0, 0, 0, 5, 6, 6, 6, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert3312_valid : lpqSparseCertificateCheck lpqOrder10Cert3312 = true := by
  decide +kernel

theorem lpqOrder10Cert3312_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3312 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3312_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3312.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3312 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3312 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3312 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3312 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3312 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3312 lpqOrder10Cert3312_semantic_valid) s

theorem lpqOrder10Cert3312_real_primal_bound (x : Fin lpqOrder10Cert3312.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3312 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3312 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3312 lpqOrder10Cert3312_valid x h

def lpqOrder10Cert3313 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9753,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (5, 7)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 4, 2, 0, 2, 5, 1, 3, 3, 4, 4, 4, 2, 2, 0, 5, 1, 3, 3, 1, 1, 1, 3, 5, 5, 0, 4, 2, 2, 3, 3, 3, 1, 1, 1, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 7, 7, 0, 3, 0, 0, 6, 1, 6, 8, 7, 7, 1, 3, 1, 0, 6, 6, 2, 9, 7, 7, 2, 3, 0, 2, 8, 8, 9, 3, 7, 7, 0, 3, 3, 3, 8, 8, 9, 7, 4, 7, 0, 4, 3, 3, 8, 8, 9, 7, 7, 5, 0, 5, 3, 3, 6, 6, 6, 8, 7, 7, 6, 3, 0, 0, 8, 8, 9, 7, 7, 7, 0, 7, 3, 3, 8, 8, 6, 8, 7, 7, 0, 3, 8, 0, 9, 6, 9, 9, 7, 7, 0, 3, 0, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(88, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3313_valid : lpqSparseCertificateCheck lpqOrder10Cert3313 = true := by
  decide +kernel

theorem lpqOrder10Cert3313_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3313 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3313_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3313.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3313 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3313 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3313 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3313 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3313 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3313 lpqOrder10Cert3313_semantic_valid) s

theorem lpqOrder10Cert3313_real_primal_bound (x : Fin lpqOrder10Cert3313.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3313 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3313 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3313 lpqOrder10Cert3313_valid x h

def lpqOrder10Cert3314 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9759,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8), (6, 8)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 1, 2, 1, 2, 0, 2, 2, 3, 3, 1, 1, 2, 3, 2, 2, 0, 2, 3, 3, 1, 3, 2, 1, 2, 2, 2, 0, 5, 3, 3, 1, 4, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 4, 1, 3, 3, 3, 2, 0, 2, 2, 1, 2, 3, 1, 1, 3, 2, 2, 0, 2, 1, 2, 1, 1, 3, 1, 4, 2, 2, 0, 3, 2, 2, 2, 2, 4, 1, 1, 1, 3, 0, 3, 1, 3, 1, 1, 4, 2, 2, 2, 3, 0],
  parents := [0, 7, 9, 7, 8, 0, 8, 0, 5, 0, 7, 1, 6, 7, 8, 8, 1, 1, 6, 2, 9, 6, 2, 9, 8, 8, 2, 1, 6, 2, 7, 7, 9, 3, 8, 0, 1, 3, 5, 3, 5, 6, 6, 7, 4, 8, 8, 0, 4, 0, 5, 7, 9, 7, 8, 5, 8, 0, 5, 0, 7, 6, 6, 7, 8, 8, 6, 1, 6, 2, 7, 7, 9, 7, 8, 0, 1, 7, 5, 0, 5, 6, 6, 7, 8, 8, 8, 0, 8, 0, 9, 7, 9, 9, 8, 0, 2, 0, 5, 9],
  demands := [(3, 8), (4, 7), (4, 9)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3314_valid : lpqSparseCertificateCheck lpqOrder10Cert3314 = true := by
  decide +kernel

theorem lpqOrder10Cert3314_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3314 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3314_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3314.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3314 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3314 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3314 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3314 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3314 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3314 lpqOrder10Cert3314_semantic_valid) s

theorem lpqOrder10Cert3314_real_primal_bound (x : Fin lpqOrder10Cert3314.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3314 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3314 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3314 lpqOrder10Cert3314_valid x h

def lpqOrder10Cert3315 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9760,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 2, 5, 1, 7, 8, 8, 1, 0, 1, 1, 2, 6, 7, 2, 9, 9, 0, 2, 2, 0, 2, 8, 8, 9, 3, 8, 0, 0, 1, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 2, 6, 5, 6, 8, 8, 0, 6, 2, 0, 2, 5, 7, 7, 8, 8, 1, 2, 7, 1, 2, 8, 8, 6, 8, 8, 0, 0, 1, 8, 3, 6, 7, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3315_valid : lpqSparseCertificateCheck lpqOrder10Cert3315 = true := by
  decide +kernel

theorem lpqOrder10Cert3315_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3315 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3315_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3315.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3315 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3315 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3315 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3315 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3315 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3315 lpqOrder10Cert3315_semantic_valid) s

theorem lpqOrder10Cert3315_real_primal_bound (x : Fin lpqOrder10Cert3315.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3315 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3315 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3315 lpqOrder10Cert3315_valid x h

def lpqOrder10Cert3316 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9761,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 3, 1, 2, 2, 2, 0, 4, 4, 3, 1, 3, 1, 2, 2, 4, 4, 0, 2, 3, 3, 1, 3, 2, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 9, 8, 8, 2, 0, 0, 2, 7, 7, 9, 3, 8, 8, 0, 3, 0, 3, 8, 8, 6, 7, 4, 8, 0, 0, 4, 0, 8, 8, 6, 7, 8, 5, 0, 0, 5, 0, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3316_valid : lpqSparseCertificateCheck lpqOrder10Cert3316 = true := by
  decide +kernel

theorem lpqOrder10Cert3316_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3316 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3316_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3316.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3316 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3316 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3316 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3316 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3316 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3316 lpqOrder10Cert3316_semantic_valid) s

theorem lpqOrder10Cert3316_real_primal_bound (x : Fin lpqOrder10Cert3316.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3316 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3316 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3316 lpqOrder10Cert3316_valid x h

def lpqOrder10Cert3317 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9762,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 8, 9, 8, 0, 0, 2, 0, 0, 5, 1, 8, 9, 8, 1, 1, 2, 1, 0, 8, 8, 2, 7, 8, 0, 0, 2, 2, 3, 9, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 5, 8, 9, 8, 5, 0, 2, 0, 0, 6, 6, 8, 9, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 3, 8, 8, 8, 9, 8, 0, 0, 2, 8, 0, 9, 5, 8, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3317_valid : lpqSparseCertificateCheck lpqOrder10Cert3317 = true := by
  decide +kernel

theorem lpqOrder10Cert3317_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3317 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3317_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3317.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3317 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3317 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3317 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3317 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3317 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3317 lpqOrder10Cert3317_semantic_valid) s

theorem lpqOrder10Cert3317_real_primal_bound (x : Fin lpqOrder10Cert3317.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3317 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3317 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3317 lpqOrder10Cert3317_valid x h

def lpqOrder10Cert3318 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9763,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 1, 0, 1, 6, 1, 7, 7, 8, 0, 1, 1, 1, 1, 8, 7, 2, 7, 8, 0, 1, 2, 2, 1, 6, 7, 7, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 6, 8, 7, 8, 5, 0, 1, 0, 1, 6, 6, 8, 7, 8, 0, 6, 1, 0, 1, 6, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 7, 8, 0, 0, 1, 8, 1, 6, 9, 7, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3318_valid : lpqSparseCertificateCheck lpqOrder10Cert3318 = true := by
  decide +kernel

theorem lpqOrder10Cert3318_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3318 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3318_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3318.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3318 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3318 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3318 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3318 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3318 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3318 lpqOrder10Cert3318_semantic_valid) s

theorem lpqOrder10Cert3318_real_primal_bound (x : Fin lpqOrder10Cert3318.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3318 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3318 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3318 lpqOrder10Cert3318_valid x h

def lpqOrder10Cert3319 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9764,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 2, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 4, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 0, 6, 7, 2, 8, 8, 0, 2, 2, 2, 0, 8, 8, 8, 3, 8, 0, 0, 1, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 8, 8, 1, 2, 7, 1, 0, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 5, 6, 9, 9, 0, 0, 1, 0, 9],
  demands := [(7, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3319_valid : lpqSparseCertificateCheck lpqOrder10Cert3319 = true := by
  decide +kernel

theorem lpqOrder10Cert3319_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3319 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3319_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3319.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3319 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3319 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3319 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3319 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3319 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3319 lpqOrder10Cert3319_semantic_valid) s

theorem lpqOrder10Cert3319_real_primal_bound (x : Fin lpqOrder10Cert3319.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3319 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3319 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3319 lpqOrder10Cert3319_valid x h

def lpqOrder10Cert3320 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9766,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 0, 1, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 0, 6, 7, 2, 8, 8, 0, 2, 2, 2, 0, 9, 8, 8, 3, 8, 1, 2, 1, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 9, 9, 5, 0, 0, 1, 0, 6, 5, 6, 9, 9, 0, 6, 0, 2, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 9, 0, 0, 0, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3320_valid : lpqSparseCertificateCheck lpqOrder10Cert3320 = true := by
  decide +kernel

theorem lpqOrder10Cert3320_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3320 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3320_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3320.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3320 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3320 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3320 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3320 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3320 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3320 lpqOrder10Cert3320_semantic_valid) s

theorem lpqOrder10Cert3320_real_primal_bound (x : Fin lpqOrder10Cert3320.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3320 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3320 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3320 lpqOrder10Cert3320_valid x h

def lpqOrder10Cert3321 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9767,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 0, 0, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 0, 6, 7, 2, 8, 8, 0, 2, 2, 2, 0, 8, 8, 8, 3, 8, 0, 0, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 8, 8, 5, 0, 0, 0, 0, 6, 5, 6, 8, 8, 0, 6, 0, 0, 0, 7, 7, 7, 8, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3321_valid : lpqSparseCertificateCheck lpqOrder10Cert3321 = true := by
  decide +kernel

theorem lpqOrder10Cert3321_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3321 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3321_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3321.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3321 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3321 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3321 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3321 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3321 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3321 lpqOrder10Cert3321_semantic_valid) s

theorem lpqOrder10Cert3321_real_primal_bound (x : Fin lpqOrder10Cert3321.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3321 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3321 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3321 lpqOrder10Cert3321_valid x h

def lpqOrder10Cert3322 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9768,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 1, 3, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 6, 8, 0, 1, 0, 0, 1, 7, 1, 6, 6, 8, 0, 1, 1, 1, 1, 7, 6, 2, 6, 8, 0, 2, 2, 2, 1, 7, 6, 6, 3, 9, 0, 3, 1, 1, 3, 8, 8, 8, 9, 4, 0, 1, 0, 4, 4, 5, 7, 7, 6, 8, 5, 1, 0, 0, 1, 7, 6, 6, 6, 8, 0, 6, 1, 1, 1, 7, 7, 7, 6, 8, 0, 1, 7, 0, 1, 8, 8, 8, 6, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3322_valid : lpqSparseCertificateCheck lpqOrder10Cert3322 = true := by
  decide +kernel

theorem lpqOrder10Cert3322_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3322 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3322_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3322.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3322 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3322 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3322 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3322 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3322 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3322 lpqOrder10Cert3322_semantic_valid) s

theorem lpqOrder10Cert3322_real_primal_bound (x : Fin lpqOrder10Cert3322.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3322 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3322 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3322 lpqOrder10Cert3322_valid x h

def lpqOrder10Cert3323 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9769,
  edges := [(0, 4), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 4, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 3, 3, 0],
  parents := [0, 8, 6, 8, 0, 9, 0, 2, 0, 4, 8, 1, 7, 7, 9, 1, 9, 1, 1, 5, 6, 7, 2, 7, 0, 9, 2, 2, 0, 6, 8, 7, 7, 3, 0, 1, 2, 3, 3, 5, 4, 8, 6, 8, 4, 9, 0, 2, 0, 4, 8, 5, 7, 7, 9, 5, 9, 1, 1, 5, 6, 8, 6, 8, 0, 9, 6, 2, 0, 6, 8, 7, 7, 7, 9, 1, 2, 7, 1, 5, 8, 8, 6, 8, 0, 1, 0, 1, 8, 4, 4, 5, 6, 8, 9, 9, 9, 1, 0, 9],
  demands := [(3, 9), (4, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3323_valid : lpqSparseCertificateCheck lpqOrder10Cert3323 = true := by
  decide +kernel

theorem lpqOrder10Cert3323_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3323 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3323_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3323.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3323 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3323 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3323 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3323 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3323 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3323 lpqOrder10Cert3323_semantic_valid) s

theorem lpqOrder10Cert3323_real_primal_bound (x : Fin lpqOrder10Cert3323.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3323 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3323 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3323 lpqOrder10Cert3323_valid x h

def lpqOrder10Cert3324 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9770,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 1, 5, 7, 7, 3, 9, 1, 2, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 0, 1, 6, 5, 6, 7, 8, 0, 6, 2, 0, 1, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 7, 8, 0, 0, 1, 8, 1, 5, 9, 7, 9, 9, 1, 0, 1, 1, 9],
  demands := [(0, 3), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3324_valid : lpqSparseCertificateCheck lpqOrder10Cert3324 = true := by
  decide +kernel

theorem lpqOrder10Cert3324_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3324 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3324_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3324.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3324 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3324 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3324 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3324 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3324 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3324 lpqOrder10Cert3324_semantic_valid) s

theorem lpqOrder10Cert3324_real_primal_bound (x : Fin lpqOrder10Cert3324.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3324 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3324 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3324 lpqOrder10Cert3324_valid x h

def lpqOrder10Cert3325 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9771,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 2, 5, 1, 7, 7, 8, 1, 0, 1, 1, 2, 6, 7, 2, 7, 9, 0, 2, 2, 0, 2, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 9, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 2, 6, 5, 6, 8, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 8, 1, 2, 7, 1, 2, 8, 8, 6, 8, 8, 0, 0, 1, 8, 3, 6, 7, 9, 9, 9, 0, 2, 2, 3, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3325_valid : lpqSparseCertificateCheck lpqOrder10Cert3325 = true := by
  decide +kernel

theorem lpqOrder10Cert3325_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3325 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3325_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3325.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3325 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3325 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3325 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3325 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3325 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3325 lpqOrder10Cert3325_semantic_valid) s

theorem lpqOrder10Cert3325_real_primal_bound (x : Fin lpqOrder10Cert3325.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3325 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3325 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3325 lpqOrder10Cert3325_valid x h

def lpqOrder10Cert3326 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9772,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 1, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 1, 5, 7, 7, 3, 8, 1, 2, 3, 3, 3, 5, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 1, 1, 6, 5, 6, 7, 8, 0, 6, 2, 2, 1, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 7, 9, 9, 1, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3326_valid : lpqSparseCertificateCheck lpqOrder10Cert3326 = true := by
  decide +kernel

theorem lpqOrder10Cert3326_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3326 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3326_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3326.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3326 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3326 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3326 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3326 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3326 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3326 lpqOrder10Cert3326_semantic_valid) s

theorem lpqOrder10Cert3326_real_primal_bound (x : Fin lpqOrder10Cert3326.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3326 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3326 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3326 lpqOrder10Cert3326_valid x h

def lpqOrder10Cert3327 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9773,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 1, 8, 7, 7, 3, 8, 1, 2, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 1, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 2, 0, 1, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 5, 9, 7, 9, 9, 1, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3327_valid : lpqSparseCertificateCheck lpqOrder10Cert3327 = true := by
  decide +kernel

theorem lpqOrder10Cert3327_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3327 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3327_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3327.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3327 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3327 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3327 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3327 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3327 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3327 lpqOrder10Cert3327_semantic_valid) s

theorem lpqOrder10Cert3327_real_primal_bound (x : Fin lpqOrder10Cert3327.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3327 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3327 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3327 lpqOrder10Cert3327_valid x h

def lpqOrder10Cert3328 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9779,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 0, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 0, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 6, 7, 8, 9, 0, 7, 0, 0, 8, 6, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3328_valid : lpqSparseCertificateCheck lpqOrder10Cert3328 = true := by
  decide +kernel

theorem lpqOrder10Cert3328_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3328 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3328_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3328.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3328 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3328 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3328 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3328 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3328 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3328 lpqOrder10Cert3328_semantic_valid) s

theorem lpqOrder10Cert3328_real_primal_bound (x : Fin lpqOrder10Cert3328.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3328 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3328 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3328 lpqOrder10Cert3328_valid x h

def lpqOrder10Cert3329 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9780,
  edges := [(0, 5), (0, 6), (0, 7), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 4, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 0, 0, 0, 1, 1, 6, 1, 6, 7, 8, 0, 1, 1, 1, 1, 6, 6, 2, 7, 8, 0, 2, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 1, 6, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 6, 7, 8, 5, 0, 0, 1, 1, 6, 6, 6, 7, 8, 0, 6, 0, 1, 1, 7, 7, 7, 7, 8, 0, 0, 7, 1, 1, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 6, 9, 9, 7, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 8), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3329_valid : lpqSparseCertificateCheck lpqOrder10Cert3329 = true := by
  decide +kernel

theorem lpqOrder10Cert3329_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3329 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3329_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3329.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3329 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3329 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3329 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3329 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3329 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3329 lpqOrder10Cert3329_semantic_valid) s

theorem lpqOrder10Cert3329_real_primal_bound (x : Fin lpqOrder10Cert3329.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3329 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3329 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3329 lpqOrder10Cert3329_valid x h

def lpqOrder10Cert3330 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9781,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 1, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 2, 5, 7, 7, 3, 9, 1, 2, 3, 1, 3, 8, 8, 8, 9, 4, 0, 0, 1, 4, 4, 5, 5, 6, 7, 8, 5, 0, 1, 0, 1, 6, 5, 6, 7, 8, 0, 6, 2, 0, 2, 5, 7, 7, 7, 8, 1, 2, 7, 1, 1, 8, 8, 8, 7, 8, 0, 0, 1, 8, 1, 5, 9, 9, 9, 9, 1, 2, 1, 1, 9],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3330_valid : lpqSparseCertificateCheck lpqOrder10Cert3330 = true := by
  decide +kernel

theorem lpqOrder10Cert3330_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3330 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3330_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3330.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3330 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3330 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3330 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3330 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3330 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3330 lpqOrder10Cert3330_semantic_valid) s

theorem lpqOrder10Cert3330_real_primal_bound (x : Fin lpqOrder10Cert3330.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3330 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3330 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3330 lpqOrder10Cert3330_valid x h

def lpqOrder10Cert3331 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9782,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 4, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 1, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 1, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 1, 6, 5, 6, 7, 8, 0, 6, 0, 0, 1, 7, 7, 7, 7, 8, 0, 0, 7, 0, 1, 8, 8, 8, 8, 8, 0, 0, 0, 8, 1, 5, 9, 7, 9, 9, 1, 0, 1, 1, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3331_valid : lpqSparseCertificateCheck lpqOrder10Cert3331 = true := by
  decide +kernel

theorem lpqOrder10Cert3331_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3331 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3331_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3331.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3331 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3331 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3331 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3331 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3331 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3331 lpqOrder10Cert3331_semantic_valid) s

theorem lpqOrder10Cert3331_real_primal_bound (x : Fin lpqOrder10Cert3331.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3331 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3331 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3331 lpqOrder10Cert3331_valid x h

def lpqOrder10Cert3332 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9784,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 5, 3, 0, 4, 4, 4, 2, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 6, 6, 9, 0, 1, 1, 1, 0, 9, 1, 6, 6, 8, 0, 1, 1, 1, 1, 9, 6, 2, 6, 8, 0, 2, 2, 2, 1, 9, 6, 6, 3, 8, 0, 3, 3, 3, 1, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 9, 6, 6, 9, 5, 1, 1, 1, 0, 9, 6, 6, 6, 8, 0, 6, 1, 1, 1, 9, 7, 7, 7, 8, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 6, 6, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (0, 3), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3332_valid : lpqSparseCertificateCheck lpqOrder10Cert3332 = true := by
  decide +kernel

theorem lpqOrder10Cert3332_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3332 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3332_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3332.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3332 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3332 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3332 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3332 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3332 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3332 lpqOrder10Cert3332_semantic_valid) s

theorem lpqOrder10Cert3332_real_primal_bound (x : Fin lpqOrder10Cert3332.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3332 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3332 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3332 lpqOrder10Cert3332_valid x h

def lpqOrder10Cert3333 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9785,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 4, 2, 2, 1, 3, 1, 3, 1, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 6, 7, 7, 1, 0, 1, 0, 1, 6, 5, 2, 8, 8, 0, 2, 3, 2, 3, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 1, 5, 7, 8, 7, 7, 1, 0, 7, 3, 1, 8, 5, 8, 8, 8, 0, 0, 3, 8, 3, 5, 9, 8, 9, 9, 1, 0, 1, 3, 9],
  demands := [(1, 2), (6, 7), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3333_valid : lpqSparseCertificateCheck lpqOrder10Cert3333 = true := by
  decide +kernel

theorem lpqOrder10Cert3333_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3333 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3333_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3333.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3333 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3333 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3333 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3333 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3333 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3333 lpqOrder10Cert3333_semantic_valid) s

theorem lpqOrder10Cert3333_real_primal_bound (x : Fin lpqOrder10Cert3333.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3333 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3333 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3333 lpqOrder10Cert3333_valid x h

def lpqOrder10Cert3334 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9786,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 1, 1, 1, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 1, 2, 1, 5, 7, 8, 3, 7, 1, 2, 3, 3, 3, 5, 7, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 1, 1, 1, 6, 5, 6, 8, 8, 0, 6, 1, 2, 1, 5, 7, 8, 7, 7, 1, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 5, 9, 8, 9, 9, 1, 0, 1, 1, 9],
  demands := [(0, 3), (0, 4), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(479, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3334_valid : lpqSparseCertificateCheck lpqOrder10Cert3334 = true := by
  decide +kernel

theorem lpqOrder10Cert3334_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3334 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3334_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3334.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3334 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3334 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3334 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3334 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3334 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3334 lpqOrder10Cert3334_semantic_valid) s

theorem lpqOrder10Cert3334_real_primal_bound (x : Fin lpqOrder10Cert3334.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3334 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3334 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3334 lpqOrder10Cert3334_valid x h

def lpqOrder10Cert3335 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9787,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 1, 2, 1, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 1, 5, 7, 8, 7, 7, 1, 0, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 1, 5, 9, 8, 9, 9, 1, 0, 1, 1, 9],
  demands := [(6, 7), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3335_valid : lpqSparseCertificateCheck lpqOrder10Cert3335 = true := by
  decide +kernel

theorem lpqOrder10Cert3335_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3335 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3335_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3335.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3335 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3335 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3335 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3335 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3335 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3335 lpqOrder10Cert3335_semantic_valid) s

theorem lpqOrder10Cert3335_real_primal_bound (x : Fin lpqOrder10Cert3335.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3335 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3335 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3335 lpqOrder10Cert3335_valid x h

def lpqOrder10Cert3336 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9793,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 3, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 0, 0, 6, 6, 2, 7, 8, 8, 2, 0, 2, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 0, 8, 6, 8, 7, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 7, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3336_valid : lpqSparseCertificateCheck lpqOrder10Cert3336 = true := by
  decide +kernel

theorem lpqOrder10Cert3336_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3336 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3336_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3336.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3336 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3336 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3336 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3336 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3336 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3336 lpqOrder10Cert3336_semantic_valid) s

theorem lpqOrder10Cert3336_real_primal_bound (x : Fin lpqOrder10Cert3336.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3336 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3336 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3336 lpqOrder10Cert3336_valid x h

def lpqOrder10Cert3337 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9794,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 4, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 9, 0, 0, 1, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 9, 0, 2, 1, 2, 0, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 9, 7, 8, 7, 4, 1, 0, 4, 1, 4, 5, 5, 6, 8, 9, 5, 0, 1, 0, 0, 6, 5, 6, 8, 9, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 1, 8, 8, 8, 8, 9, 0, 0, 1, 8, 0, 9, 9, 6, 9, 9, 0, 0, 1, 0, 9],
  demands := [(2, 4), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3337_valid : lpqSparseCertificateCheck lpqOrder10Cert3337 = true := by
  decide +kernel

theorem lpqOrder10Cert3337_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3337 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3337_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3337.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3337 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3337 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3337 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3337 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3337 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3337 lpqOrder10Cert3337_semantic_valid) s

theorem lpqOrder10Cert3337_real_primal_bound (x : Fin lpqOrder10Cert3337.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3337 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3337 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3337 lpqOrder10Cert3337_valid x h

def lpqOrder10Cert3338 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9795,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 1, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 6, 8, 0, 1, 1, 0, 1, 8, 1, 6, 6, 8, 0, 1, 1, 1, 1, 8, 6, 2, 6, 8, 0, 2, 2, 2, 2, 8, 6, 6, 3, 9, 0, 3, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 6, 8, 5, 1, 1, 0, 1, 8, 6, 6, 6, 8, 0, 6, 1, 1, 1, 8, 7, 7, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 6, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3338_valid : lpqSparseCertificateCheck lpqOrder10Cert3338 = true := by
  decide +kernel

theorem lpqOrder10Cert3338_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3338 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3338_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3338.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3338 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3338 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3338 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3338 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3338 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3338 lpqOrder10Cert3338_semantic_valid) s

theorem lpqOrder10Cert3338_real_primal_bound (x : Fin lpqOrder10Cert3338.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3338 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3338 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3338 lpqOrder10Cert3338_valid x h

def lpqOrder10Cert3339 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9796,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 9, 7, 7, 1, 0, 1, 1, 1, 6, 9, 2, 9, 9, 0, 2, 1, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 8, 7, 9, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 9, 7, 7, 1, 0, 7, 1, 1, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3339_valid : lpqSparseCertificateCheck lpqOrder10Cert3339 = true := by
  decide +kernel

theorem lpqOrder10Cert3339_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3339 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3339_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3339.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3339 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3339 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3339 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3339 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3339 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3339 lpqOrder10Cert3339_semantic_valid) s

theorem lpqOrder10Cert3339_real_primal_bound (x : Fin lpqOrder10Cert3339.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3339 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3339 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3339 lpqOrder10Cert3339_valid x h

def lpqOrder10Cert3340 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9798,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 1, 0, 2, 5, 1, 8, 7, 7, 1, 0, 1, 1, 3, 6, 8, 2, 9, 9, 0, 2, 1, 2, 2, 5, 7, 9, 3, 7, 1, 2, 3, 1, 3, 5, 7, 9, 7, 4, 1, 2, 4, 1, 4, 5, 5, 6, 7, 7, 5, 0, 1, 0, 2, 6, 5, 6, 9, 9, 0, 6, 1, 0, 2, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 8, 8, 8, 7, 7, 0, 0, 1, 8, 2, 6, 8, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 3), (0, 4), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3340_valid : lpqSparseCertificateCheck lpqOrder10Cert3340 = true := by
  decide +kernel

theorem lpqOrder10Cert3340_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3340 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3340_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3340.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3340 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3340 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3340 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3340 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3340 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3340 lpqOrder10Cert3340_semantic_valid) s

theorem lpqOrder10Cert3340_real_primal_bound (x : Fin lpqOrder10Cert3340.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3340 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3340 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3340 lpqOrder10Cert3340_valid x h

def lpqOrder10Cert3341 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9799,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 7, 0, 0, 1, 0, 2, 5, 1, 6, 7, 7, 1, 0, 1, 1, 3, 6, 5, 2, 9, 9, 0, 2, 3, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 5, 7, 9, 7, 4, 1, 2, 4, 1, 4, 5, 5, 6, 8, 7, 5, 0, 1, 0, 2, 6, 5, 6, 8, 9, 0, 6, 1, 0, 2, 5, 7, 9, 7, 7, 1, 0, 7, 1, 3, 8, 8, 6, 8, 7, 0, 0, 1, 8, 3, 6, 7, 9, 9, 9, 0, 2, 3, 3, 9],
  demands := [(0, 4), (1, 2), (5, 9), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(461, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3341_valid : lpqSparseCertificateCheck lpqOrder10Cert3341 = true := by
  decide +kernel

theorem lpqOrder10Cert3341_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3341 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3341_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3341.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3341 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3341 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3341 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3341 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3341 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3341 lpqOrder10Cert3341_semantic_valid) s

theorem lpqOrder10Cert3341_real_primal_bound (x : Fin lpqOrder10Cert3341.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3341 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3341 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3341 lpqOrder10Cert3341_valid x h

def lpqOrder10Cert3342 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9800,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 7, 0, 0, 1, 0, 2, 5, 1, 8, 7, 7, 1, 0, 1, 1, 3, 6, 8, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 5, 7, 9, 7, 4, 1, 2, 4, 1, 4, 5, 5, 6, 8, 7, 5, 0, 1, 0, 2, 6, 5, 6, 8, 9, 0, 6, 1, 0, 2, 5, 7, 8, 7, 7, 1, 0, 7, 1, 3, 8, 8, 8, 8, 7, 0, 0, 1, 8, 2, 6, 8, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 4), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3342_valid : lpqSparseCertificateCheck lpqOrder10Cert3342 = true := by
  decide +kernel

theorem lpqOrder10Cert3342_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3342 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3342_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3342.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3342 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3342 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3342 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3342 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3342 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3342 lpqOrder10Cert3342_semantic_valid) s

theorem lpqOrder10Cert3342_real_primal_bound (x : Fin lpqOrder10Cert3342.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3342 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3342 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3342 lpqOrder10Cert3342_valid x h

def lpqOrder10Cert3343 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9801,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 1, 3, 1, 3, 1, 2, 4, 0, 2, 2, 3, 1, 3, 1, 3, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 4, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 1, 2, 1, 5, 1, 6, 7, 7, 1, 0, 1, 3, 1, 6, 5, 2, 8, 8, 0, 2, 3, 2, 3, 5, 7, 8, 3, 7, 1, 2, 3, 3, 3, 5, 7, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 1, 2, 1, 6, 5, 6, 8, 8, 0, 6, 1, 2, 1, 5, 7, 8, 7, 7, 1, 0, 7, 3, 1, 6, 7, 8, 8, 8, 0, 2, 3, 8, 3, 5, 9, 8, 9, 9, 1, 0, 1, 3, 9],
  demands := [(0, 3), (0, 4), (1, 2), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(461, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3343_valid : lpqSparseCertificateCheck lpqOrder10Cert3343 = true := by
  decide +kernel

theorem lpqOrder10Cert3343_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3343 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3343_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3343.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3343 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3343 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3343 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3343 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3343 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3343 lpqOrder10Cert3343_semantic_valid) s

theorem lpqOrder10Cert3343_real_primal_bound (x : Fin lpqOrder10Cert3343.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3343 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3343 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3343 lpqOrder10Cert3343_valid x h

def lpqOrder10Cert3344 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9802,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 2, 5, 1, 6, 7, 7, 1, 0, 1, 1, 3, 6, 5, 2, 9, 9, 0, 2, 3, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 8, 7, 9, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 2, 6, 5, 6, 8, 8, 0, 6, 1, 0, 2, 5, 7, 9, 7, 7, 1, 0, 7, 1, 3, 8, 8, 6, 8, 8, 0, 0, 1, 8, 3, 6, 7, 9, 9, 9, 0, 2, 3, 3, 9],
  demands := [(1, 2), (5, 9), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3344_valid : lpqSparseCertificateCheck lpqOrder10Cert3344 = true := by
  decide +kernel

theorem lpqOrder10Cert3344_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3344 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3344_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3344.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3344 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3344 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3344 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3344 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3344 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3344 lpqOrder10Cert3344_semantic_valid) s

theorem lpqOrder10Cert3344_real_primal_bound (x : Fin lpqOrder10Cert3344.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3344 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3344 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3344 lpqOrder10Cert3344_valid x h

def lpqOrder10Cert3345 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9803,
  edges := [(0, 5), (0, 6), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 1, 2, 1, 5, 1, 9, 7, 7, 1, 0, 1, 3, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 5, 7, 8, 3, 7, 1, 2, 3, 3, 3, 5, 7, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 1, 2, 1, 6, 5, 6, 8, 8, 0, 6, 1, 2, 2, 5, 7, 9, 7, 7, 1, 0, 7, 3, 1, 6, 9, 8, 8, 8, 0, 2, 3, 8, 2, 5, 9, 9, 9, 9, 1, 2, 1, 2, 9],
  demands := [(0, 3), (0, 4), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3345_valid : lpqSparseCertificateCheck lpqOrder10Cert3345 = true := by
  decide +kernel

theorem lpqOrder10Cert3345_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3345 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3345_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3345.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3345 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3345 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3345 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3345 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3345 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3345 lpqOrder10Cert3345_semantic_valid) s

theorem lpqOrder10Cert3345_real_primal_bound (x : Fin lpqOrder10Cert3345.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3345 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3345 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3345 lpqOrder10Cert3345_valid x h

def lpqOrder10Cert3346 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9804,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 2, 0, 5, 1, 9, 7, 7, 1, 0, 1, 3, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 9, 7, 8, 3, 7, 1, 2, 3, 3, 3, 9, 7, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 2, 0, 6, 5, 6, 9, 9, 0, 6, 1, 2, 0, 5, 7, 9, 7, 7, 1, 0, 7, 3, 1, 6, 9, 8, 8, 8, 0, 2, 3, 8, 2, 9, 9, 9, 9, 9, 0, 0, 1, 2, 9],
  demands := [(5, 8), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3346_valid : lpqSparseCertificateCheck lpqOrder10Cert3346 = true := by
  decide +kernel

theorem lpqOrder10Cert3346_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3346 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3346_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3346.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3346 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3346 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3346 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3346 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3346 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3346 lpqOrder10Cert3346_semantic_valid) s

theorem lpqOrder10Cert3346_real_primal_bound (x : Fin lpqOrder10Cert3346.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3346 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3346 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3346 lpqOrder10Cert3346_valid x h

def lpqOrder10Cert3347 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9810,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 0, 0, 6, 6, 2, 7, 8, 8, 2, 0, 2, 0, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 6, 7, 8, 8, 0, 7, 0, 0, 8, 6, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 4), (1, 5), (2, 3)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3347_valid : lpqSparseCertificateCheck lpqOrder10Cert3347 = true := by
  decide +kernel

theorem lpqOrder10Cert3347_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3347 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3347_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3347.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3347 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3347 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3347 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3347 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3347 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3347 lpqOrder10Cert3347_semantic_valid) s

theorem lpqOrder10Cert3347_real_primal_bound (x : Fin lpqOrder10Cert3347.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3347 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3347 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3347 lpqOrder10Cert3347_valid x h

def lpqOrder10Cert3348 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9811,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 9, 7, 7, 1, 0, 1, 0, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 9, 7, 7, 1, 0, 7, 3, 1, 8, 5, 8, 8, 8, 0, 0, 3, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3348_valid : lpqSparseCertificateCheck lpqOrder10Cert3348 = true := by
  decide +kernel

theorem lpqOrder10Cert3348_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3348 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3348_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3348.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3348 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3348 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3348 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3348 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3348 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3348 lpqOrder10Cert3348_semantic_valid) s

theorem lpqOrder10Cert3348_real_primal_bound (x : Fin lpqOrder10Cert3348.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3348 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3348 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3348 lpqOrder10Cert3348_valid x h

def lpqOrder10Cert3349 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9814,
  edges := [(0, 5), (0, 6), (0, 8), (1, 5), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 1, 5, 1, 9, 7, 7, 1, 0, 1, 0, 1, 6, 9, 2, 8, 8, 0, 2, 3, 2, 2, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 1, 6, 5, 6, 8, 8, 0, 6, 1, 0, 2, 5, 7, 9, 7, 7, 1, 0, 7, 3, 1, 8, 5, 8, 8, 8, 0, 0, 3, 8, 2, 5, 9, 9, 9, 9, 1, 2, 1, 2, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3349_valid : lpqSparseCertificateCheck lpqOrder10Cert3349 = true := by
  decide +kernel

theorem lpqOrder10Cert3349_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3349 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3349_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3349.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3349 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3349 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3349 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3349 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3349 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3349 lpqOrder10Cert3349_semantic_valid) s

theorem lpqOrder10Cert3349_real_primal_bound (x : Fin lpqOrder10Cert3349.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3349 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3349 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3349 lpqOrder10Cert3349_valid x h

def lpqOrder10Cert3350 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9815,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 9, 7, 8, 3, 7, 1, 2, 3, 3, 3, 9, 7, 8, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 1, 0, 6, 5, 6, 9, 9, 0, 6, 1, 2, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3350_valid : lpqSparseCertificateCheck lpqOrder10Cert3350 = true := by
  decide +kernel

theorem lpqOrder10Cert3350_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3350 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3350_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3350.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3350 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3350 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3350 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3350 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3350 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3350 lpqOrder10Cert3350_semantic_valid) s

theorem lpqOrder10Cert3350_real_primal_bound (x : Fin lpqOrder10Cert3350.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3350 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3350 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3350 lpqOrder10Cert3350_valid x h

def lpqOrder10Cert3351 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9818,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3351_valid : lpqSparseCertificateCheck lpqOrder10Cert3351 = true := by
  decide +kernel

theorem lpqOrder10Cert3351_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3351 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3351_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3351.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3351 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3351 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3351 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3351 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3351 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3351 lpqOrder10Cert3351_semantic_valid) s

theorem lpqOrder10Cert3351_real_primal_bound (x : Fin lpqOrder10Cert3351.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3351 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3351 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3351 lpqOrder10Cert3351_valid x h

def lpqOrder10Cert3352 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9828,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 1, 6, 7, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 5, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3352_valid : lpqSparseCertificateCheck lpqOrder10Cert3352 = true := by
  decide +kernel

theorem lpqOrder10Cert3352_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3352 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3352_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3352.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3352 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3352 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3352 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3352 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3352 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3352 lpqOrder10Cert3352_semantic_valid) s

theorem lpqOrder10Cert3352_real_primal_bound (x : Fin lpqOrder10Cert3352.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3352 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3352 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3352 lpqOrder10Cert3352_valid x h

def lpqOrder10Cert3353 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9829,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3353_valid : lpqSparseCertificateCheck lpqOrder10Cert3353 = true := by
  decide +kernel

theorem lpqOrder10Cert3353_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3353 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3353_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3353.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3353 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3353 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3353 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3353 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3353 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3353 lpqOrder10Cert3353_semantic_valid) s

theorem lpqOrder10Cert3353_real_primal_bound (x : Fin lpqOrder10Cert3353.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3353 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3353 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3353 lpqOrder10Cert3353_valid x h

def lpqOrder10Cert3354 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9830,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3354_valid : lpqSparseCertificateCheck lpqOrder10Cert3354 = true := by
  decide +kernel

theorem lpqOrder10Cert3354_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3354 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3354_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3354.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3354 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3354 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3354 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3354 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3354 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3354 lpqOrder10Cert3354_semantic_valid) s

theorem lpqOrder10Cert3354_real_primal_bound (x : Fin lpqOrder10Cert3354.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3354 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3354 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3354 lpqOrder10Cert3354_valid x h

def lpqOrder10Cert3355 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9831,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 5, 6, 7, 7, 0, 6, 0, 2, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3355_valid : lpqSparseCertificateCheck lpqOrder10Cert3355 = true := by
  decide +kernel

theorem lpqOrder10Cert3355_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3355 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3355_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3355.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3355 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3355 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3355 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3355 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3355 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3355 lpqOrder10Cert3355_semantic_valid) s

theorem lpqOrder10Cert3355_real_primal_bound (x : Fin lpqOrder10Cert3355.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3355 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3355 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3355 lpqOrder10Cert3355_valid x h

def lpqOrder10Cert3356 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9836,
  edges := [(0, 5), (0, 6), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 9, 9, 0, 0, 1, 1, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 7, 7, 0, 2, 2, 2, 2, 9, 7, 7, 3, 7, 1, 2, 3, 3, 3, 9, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 9, 9, 5, 0, 1, 1, 0, 6, 5, 6, 9, 9, 0, 6, 2, 2, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 5, 8, 8, 8, 8, 1, 2, 1, 8, 1, 9, 9, 9, 9, 9, 0, 0, 1, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3356_valid : lpqSparseCertificateCheck lpqOrder10Cert3356 = true := by
  decide +kernel

theorem lpqOrder10Cert3356_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3356 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3356_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3356.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3356 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3356 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3356 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3356 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3356 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3356 lpqOrder10Cert3356_semantic_valid) s

theorem lpqOrder10Cert3356_real_primal_bound (x : Fin lpqOrder10Cert3356.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3356 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3356 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3356 lpqOrder10Cert3356_valid x h

def lpqOrder10Cert3357 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9837,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 7, 7, 0, 2, 2, 2, 2, 8, 7, 7, 3, 7, 1, 2, 3, 3, 3, 8, 7, 7, 7, 4, 1, 2, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 2, 0, 0, 5, 7, 7, 7, 7, 1, 2, 7, 1, 1, 8, 8, 8, 8, 8, 0, 0, 1, 8, 0, 9, 9, 9, 9, 9, 0, 0, 1, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3357_valid : lpqSparseCertificateCheck lpqOrder10Cert3357 = true := by
  decide +kernel

theorem lpqOrder10Cert3357_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3357 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3357_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3357.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3357 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3357 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3357 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3357 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3357 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3357 lpqOrder10Cert3357_semantic_valid) s

theorem lpqOrder10Cert3357_real_primal_bound (x : Fin lpqOrder10Cert3357.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3357 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3357 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3357 lpqOrder10Cert3357_valid x h

def lpqOrder10Cert3358 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9895,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 7, 7, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 1, 1, 1, 1, 7, 7, 2, 7, 8, 0, 0, 2, 2, 2, 7, 7, 7, 3, 8, 0, 0, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 7, 7, 8, 5, 0, 0, 0, 0, 6, 6, 7, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 7, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3358_valid : lpqSparseCertificateCheck lpqOrder10Cert3358 = true := by
  decide +kernel

theorem lpqOrder10Cert3358_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3358 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3358_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3358.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3358 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3358 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3358 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3358 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3358 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3358 lpqOrder10Cert3358_semantic_valid) s

theorem lpqOrder10Cert3358_real_primal_bound (x : Fin lpqOrder10Cert3358.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3358 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3358 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3358 lpqOrder10Cert3358_valid x h

def lpqOrder10Cert3359 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 9896,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 1, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 7, 0, 0, 1, 0, 1, 6, 1, 7, 7, 7, 0, 1, 1, 1, 1, 8, 7, 2, 7, 7, 0, 1, 2, 2, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 6, 7, 7, 7, 4, 0, 1, 4, 1, 4, 5, 6, 8, 8, 7, 5, 0, 1, 0, 1, 6, 6, 8, 8, 7, 0, 6, 1, 0, 1, 6, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 8, 8, 7, 0, 0, 1, 8, 1, 6, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 4), (5, 7), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3359_valid : lpqSparseCertificateCheck lpqOrder10Cert3359 = true := by
  decide +kernel

theorem lpqOrder10Cert3359_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3359 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3359_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3359.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3359 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3359 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3359 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3359 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3359 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3359 lpqOrder10Cert3359_semantic_valid) s

theorem lpqOrder10Cert3359_real_primal_bound (x : Fin lpqOrder10Cert3359.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3359 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3359 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3359 lpqOrder10Cert3359_valid x h

end Erdos23
