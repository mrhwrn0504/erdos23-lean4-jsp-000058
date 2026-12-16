module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert3984 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11727,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 7, 7, 9, 2, 0, 0, 0, 7, 7, 6, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3984_valid : lpqSparseCertificateCheck lpqOrder10Cert3984 = true := by
  decide +kernel

theorem lpqOrder10Cert3984_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3984 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3984_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3984.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3984 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3984 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3984 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3984 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3984 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3984 lpqOrder10Cert3984_semantic_valid) s

theorem lpqOrder10Cert3984_real_primal_bound (x : Fin lpqOrder10Cert3984.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3984 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3984 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3984 lpqOrder10Cert3984_valid x h

def lpqOrder10Cert3985 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11732,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 7, 1, 0, 1, 0, 0, 6, 5, 2, 8, 8, 0, 2, 3, 2, 2, 8, 7, 8, 3, 7, 1, 0, 3, 3, 3, 8, 7, 8, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 8, 7, 7, 1, 0, 7, 3, 3, 8, 5, 8, 8, 8, 0, 0, 3, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3985_valid : lpqSparseCertificateCheck lpqOrder10Cert3985 = true := by
  decide +kernel

theorem lpqOrder10Cert3985_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3985 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3985_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3985.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3985 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3985 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3985 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3985 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3985 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3985 lpqOrder10Cert3985_semantic_valid) s

theorem lpqOrder10Cert3985_real_primal_bound (x : Fin lpqOrder10Cert3985.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3985 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3985 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3985 lpqOrder10Cert3985_valid x h

def lpqOrder10Cert3986 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11733,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 4, 2, 2, 3, 1, 3, 1, 1, 2, 4, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 8, 8, 0, 0, 1, 0, 0, 5, 1, 6, 7, 7, 1, 0, 1, 1, 0, 6, 5, 2, 9, 9, 0, 2, 3, 0, 2, 8, 7, 9, 3, 7, 1, 0, 3, 3, 3, 8, 7, 9, 7, 4, 1, 0, 4, 4, 4, 5, 5, 6, 8, 8, 5, 0, 1, 0, 0, 6, 5, 6, 8, 8, 0, 6, 1, 0, 0, 5, 7, 9, 7, 7, 1, 0, 7, 1, 3, 8, 8, 6, 8, 8, 0, 0, 1, 8, 0, 9, 5, 9, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 2), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3986_valid : lpqSparseCertificateCheck lpqOrder10Cert3986 = true := by
  decide +kernel

theorem lpqOrder10Cert3986_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3986 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3986_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3986.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3986 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3986 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3986 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3986 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3986 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3986 lpqOrder10Cert3986_semantic_valid) s

theorem lpqOrder10Cert3986_real_primal_bound (x : Fin lpqOrder10Cert3986.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3986 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3986 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3986 lpqOrder10Cert3986_valid x h

def lpqOrder10Cert3987 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11734,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 6, 8, 8, 0, 1, 1, 0, 1, 8, 1, 6, 7, 7, 0, 1, 1, 1, 1, 8, 6, 2, 7, 7, 0, 2, 2, 1, 2, 8, 7, 7, 3, 7, 0, 1, 3, 3, 3, 8, 7, 7, 7, 4, 0, 1, 4, 4, 4, 5, 8, 6, 8, 8, 5, 1, 1, 0, 1, 8, 6, 6, 7, 7, 0, 6, 1, 1, 1, 8, 7, 7, 7, 7, 0, 1, 7, 1, 1, 8, 8, 6, 8, 8, 0, 1, 1, 8, 1, 8, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3987_valid : lpqSparseCertificateCheck lpqOrder10Cert3987 = true := by
  decide +kernel

theorem lpqOrder10Cert3987_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3987 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3987_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3987.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3987 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3987 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3987 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3987 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3987 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3987 lpqOrder10Cert3987_semantic_valid) s

theorem lpqOrder10Cert3987_real_primal_bound (x : Fin lpqOrder10Cert3987.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3987 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3987 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3987 lpqOrder10Cert3987_valid x h

def lpqOrder10Cert3988 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11735,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 2, 2, 5, 1, 3, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 7, 6, 7, 7, 0, 1, 0, 0, 1, 7, 1, 6, 7, 7, 0, 1, 1, 1, 1, 7, 6, 2, 9, 9, 0, 2, 1, 1, 2, 7, 7, 9, 3, 7, 0, 1, 3, 3, 3, 7, 7, 9, 7, 4, 0, 1, 4, 4, 4, 5, 7, 6, 7, 7, 5, 1, 0, 0, 1, 7, 6, 6, 7, 7, 0, 6, 1, 1, 1, 7, 7, 6, 7, 7, 0, 1, 7, 0, 1, 8, 8, 6, 8, 8, 0, 1, 0, 8, 1, 7, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(0, 2), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3988_valid : lpqSparseCertificateCheck lpqOrder10Cert3988 = true := by
  decide +kernel

theorem lpqOrder10Cert3988_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3988 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3988_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3988.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3988 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3988 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3988 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3988 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3988 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3988 lpqOrder10Cert3988_semantic_valid) s

theorem lpqOrder10Cert3988_real_primal_bound (x : Fin lpqOrder10Cert3988.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3988 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3988 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3988 lpqOrder10Cert3988_valid x h

def lpqOrder10Cert3989 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11736,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 4, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 2, 5, 1, 8, 8, 8, 1, 0, 0, 1, 2, 6, 8, 2, 6, 8, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 2, 6, 5, 6, 6, 8, 0, 6, 0, 0, 2, 7, 5, 7, 7, 8, 0, 0, 7, 0, 2, 8, 8, 8, 8, 8, 0, 0, 0, 8, 2, 6, 8, 9, 9, 9, 0, 2, 2, 2, 9],
  demands := [(5, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3989_valid : lpqSparseCertificateCheck lpqOrder10Cert3989 = true := by
  decide +kernel

theorem lpqOrder10Cert3989_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3989 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3989_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3989.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3989 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3989 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3989 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3989 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3989 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3989 lpqOrder10Cert3989_semantic_valid) s

theorem lpqOrder10Cert3989_real_primal_bound (x : Fin lpqOrder10Cert3989.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3989 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3989 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3989 lpqOrder10Cert3989_valid x h

def lpqOrder10Cert3990 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11751,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 2, 1, 3, 1, 1, 2, 2, 2, 4, 0, 4, 3, 1, 3, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 0, 6, 6, 6, 3, 7, 9, 3, 0, 3, 3, 7, 7, 7, 6, 4, 9, 0, 4, 0, 0, 9, 9, 6, 9, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3990_valid : lpqSparseCertificateCheck lpqOrder10Cert3990 = true := by
  decide +kernel

theorem lpqOrder10Cert3990_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3990 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3990_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3990.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3990 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3990 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3990 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3990 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3990 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3990 lpqOrder10Cert3990_semantic_valid) s

theorem lpqOrder10Cert3990_real_primal_bound (x : Fin lpqOrder10Cert3990.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3990 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3990 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3990 lpqOrder10Cert3990_valid x h

def lpqOrder10Cert3991 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11753,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 0, 6, 8, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 5, 6, 7, 7, 0, 6, 0, 2, 0, 7, 7, 6, 7, 7, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 2, 9, 5, 9, 9, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3991_valid : lpqSparseCertificateCheck lpqOrder10Cert3991 = true := by
  decide +kernel

theorem lpqOrder10Cert3991_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3991 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3991_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3991.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3991 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3991 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3991 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3991 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3991 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3991 lpqOrder10Cert3991_semantic_valid) s

theorem lpqOrder10Cert3991_real_primal_bound (x : Fin lpqOrder10Cert3991.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3991 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3991 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3991 lpqOrder10Cert3991_valid x h

def lpqOrder10Cert3992 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11773,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 8, 7, 7, 1, 0, 1, 1, 1, 6, 8, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3992_valid : lpqSparseCertificateCheck lpqOrder10Cert3992 = true := by
  decide +kernel

theorem lpqOrder10Cert3992_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3992 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3992_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3992.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3992 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3992 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3992 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3992 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3992 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3992 lpqOrder10Cert3992_semantic_valid) s

theorem lpqOrder10Cert3992_real_primal_bound (x : Fin lpqOrder10Cert3992.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3992 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3992 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3992 lpqOrder10Cert3992_valid x h

def lpqOrder10Cert3993 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11791,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 7, 7, 7, 1, 0, 1, 1, 1, 6, 7, 2, 7, 7, 0, 2, 2, 2, 2, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 5, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3993_valid : lpqSparseCertificateCheck lpqOrder10Cert3993 = true := by
  decide +kernel

theorem lpqOrder10Cert3993_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3993 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3993_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3993.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3993 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3993 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3993 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3993 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3993 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3993 lpqOrder10Cert3993_semantic_valid) s

theorem lpqOrder10Cert3993_real_primal_bound (x : Fin lpqOrder10Cert3993.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3993 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3993 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3993 lpqOrder10Cert3993_valid x h

def lpqOrder10Cert3994 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11794,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 8, 7, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 0, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 9, 9, 6, 7, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3994_valid : lpqSparseCertificateCheck lpqOrder10Cert3994 = true := by
  decide +kernel

theorem lpqOrder10Cert3994_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3994 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3994_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3994.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3994 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3994 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3994 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3994 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3994 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3994 lpqOrder10Cert3994_semantic_valid) s

theorem lpqOrder10Cert3994_real_primal_bound (x : Fin lpqOrder10Cert3994.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3994 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3994 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3994 lpqOrder10Cert3994_valid x h

def lpqOrder10Cert3995 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11796,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 9, 8, 8, 8, 4, 1, 2, 1, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 7, 7, 6, 9, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 2, 1, 8, 3, 9, 5, 6, 9, 9, 0, 0, 0, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3995_valid : lpqSparseCertificateCheck lpqOrder10Cert3995 = true := by
  decide +kernel

theorem lpqOrder10Cert3995_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3995 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3995_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3995.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3995 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3995 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3995 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3995 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3995 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3995 lpqOrder10Cert3995_semantic_valid) s

theorem lpqOrder10Cert3995_real_primal_bound (x : Fin lpqOrder10Cert3995.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3995 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3995 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3995 lpqOrder10Cert3995_valid x h

def lpqOrder10Cert3996 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11797,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 7, 8, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 5, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 6, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3996_valid : lpqSparseCertificateCheck lpqOrder10Cert3996 = true := by
  decide +kernel

theorem lpqOrder10Cert3996_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3996 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3996_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3996.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3996 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3996 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3996 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3996 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3996 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3996 lpqOrder10Cert3996_semantic_valid) s

theorem lpqOrder10Cert3996_real_primal_bound (x : Fin lpqOrder10Cert3996.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3996 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3996 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3996 lpqOrder10Cert3996_valid x h

def lpqOrder10Cert3997 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11826,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 3, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 3, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 2, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 0, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 7, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3997_valid : lpqSparseCertificateCheck lpqOrder10Cert3997 = true := by
  decide +kernel

theorem lpqOrder10Cert3997_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3997 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3997_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3997.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3997 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3997 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3997 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3997 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3997 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3997 lpqOrder10Cert3997_semantic_valid) s

theorem lpqOrder10Cert3997_real_primal_bound (x : Fin lpqOrder10Cert3997.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3997 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3997 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3997 lpqOrder10Cert3997_valid x h

def lpqOrder10Cert3998 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11857,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 8, 0, 0, 0, 0, 0, 5, 1, 6, 7, 8, 1, 1, 1, 1, 0, 6, 6, 2, 7, 8, 0, 2, 2, 2, 0, 7, 7, 7, 3, 8, 0, 0, 3, 3, 3, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 7, 8, 5, 0, 0, 0, 0, 6, 6, 6, 7, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3998_valid : lpqSparseCertificateCheck lpqOrder10Cert3998 = true := by
  decide +kernel

theorem lpqOrder10Cert3998_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3998 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3998_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3998.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3998 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3998 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3998 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3998 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3998 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3998 lpqOrder10Cert3998_semantic_valid) s

theorem lpqOrder10Cert3998_real_primal_bound (x : Fin lpqOrder10Cert3998.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3998 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3998 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3998 lpqOrder10Cert3998_valid x h

def lpqOrder10Cert3999 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11884,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 0, 6, 6, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert3999_valid : lpqSparseCertificateCheck lpqOrder10Cert3999 = true := by
  decide +kernel

theorem lpqOrder10Cert3999_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert3999 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert3999_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert3999.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3999 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert3999 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert3999 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert3999 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert3999 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert3999 lpqOrder10Cert3999_semantic_valid) s

theorem lpqOrder10Cert3999_real_primal_bound (x : Fin lpqOrder10Cert3999.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert3999 x) :
    lpqSparsePrimalObjective lpqOrder10Cert3999 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert3999 lpqOrder10Cert3999_valid x h

def lpqOrder10Cert4000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11899,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 4, 4, 1, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 1, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 0, 6, 6, 6, 3, 7, 9, 3, 0, 3, 0, 7, 7, 7, 6, 4, 9, 0, 4, 0, 4, 9, 9, 6, 6, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 7, 9, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4000_valid : lpqSparseCertificateCheck lpqOrder10Cert4000 = true := by
  decide +kernel

theorem lpqOrder10Cert4000_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4000 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4000_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4000.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4000 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4000 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4000 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4000 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4000 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4000 lpqOrder10Cert4000_semantic_valid) s

theorem lpqOrder10Cert4000_real_primal_bound (x : Fin lpqOrder10Cert4000.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4000 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4000 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4000 lpqOrder10Cert4000_valid x h

def lpqOrder10Cert4001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11901,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 0, 6, 6, 2, 7, 7, 0, 2, 2, 2, 0, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 3, 9, 5, 6, 9, 9, 0, 0, 0, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4001_valid : lpqSparseCertificateCheck lpqOrder10Cert4001 = true := by
  decide +kernel

theorem lpqOrder10Cert4001_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4001 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4001_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4001.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4001 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4001 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4001 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4001 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4001 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4001 lpqOrder10Cert4001_semantic_valid) s

theorem lpqOrder10Cert4001_real_primal_bound (x : Fin lpqOrder10Cert4001.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4001 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4001 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4001 lpqOrder10Cert4001_valid x h

def lpqOrder10Cert4002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11911,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 0, 6, 6, 2, 7, 7, 0, 2, 2, 2, 0, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4002_valid : lpqSparseCertificateCheck lpqOrder10Cert4002 = true := by
  decide +kernel

theorem lpqOrder10Cert4002_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4002 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4002_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4002.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4002 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4002 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4002 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4002 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4002 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4002 lpqOrder10Cert4002_semantic_valid) s

theorem lpqOrder10Cert4002_real_primal_bound (x : Fin lpqOrder10Cert4002.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4002 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4002 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4002 lpqOrder10Cert4002_valid x h

def lpqOrder10Cert4003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11912,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 0, 6, 6, 2, 7, 7, 0, 2, 2, 2, 0, 7, 7, 7, 3, 7, 0, 0, 3, 3, 3, 7, 7, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4003_valid : lpqSparseCertificateCheck lpqOrder10Cert4003 = true := by
  decide +kernel

theorem lpqOrder10Cert4003_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4003 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4003_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4003.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4003 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4003 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4003 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4003 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4003 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4003 lpqOrder10Cert4003_semantic_valid) s

theorem lpqOrder10Cert4003_real_primal_bound (x : Fin lpqOrder10Cert4003.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4003 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4003 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4003 lpqOrder10Cert4003_valid x h

def lpqOrder10Cert4004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11944,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 2, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4004_valid : lpqSparseCertificateCheck lpqOrder10Cert4004 = true := by
  decide +kernel

theorem lpqOrder10Cert4004_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4004 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4004_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4004.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4004 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4004 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4004 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4004 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4004 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4004 lpqOrder10Cert4004_semantic_valid) s

theorem lpqOrder10Cert4004_real_primal_bound (x : Fin lpqOrder10Cert4004.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4004 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4004 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4004 lpqOrder10Cert4004_valid x h

def lpqOrder10Cert4005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11965,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 4, 3, 1, 1, 3, 2, 2, 4, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 1, 6, 6, 2, 7, 7, 9, 2, 0, 0, 2, 7, 7, 6, 3, 7, 9, 0, 3, 3, 0, 7, 7, 6, 7, 4, 9, 0, 4, 4, 0, 9, 9, 9, 7, 7, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 7, 7, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4005_valid : lpqSparseCertificateCheck lpqOrder10Cert4005 = true := by
  decide +kernel

theorem lpqOrder10Cert4005_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4005 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4005_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4005.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4005 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4005 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4005 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4005 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4005 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4005 lpqOrder10Cert4005_semantic_valid) s

theorem lpqOrder10Cert4005_real_primal_bound (x : Fin lpqOrder10Cert4005.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4005 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4005 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4005 lpqOrder10Cert4005_valid x h

def lpqOrder10Cert4006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11968,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 9, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 3, 3, 0, 9, 8, 8, 8, 4, 1, 2, 2, 4, 4, 5, 5, 6, 6, 9, 5, 0, 0, 1, 0, 6, 5, 6, 6, 9, 0, 6, 0, 2, 0, 7, 5, 7, 7, 9, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 6, 6, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4006_valid : lpqSparseCertificateCheck lpqOrder10Cert4006 = true := by
  decide +kernel

theorem lpqOrder10Cert4006_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4006 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4006_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4006.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4006 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4006 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4006 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4006 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4006 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4006 lpqOrder10Cert4006_semantic_valid) s

theorem lpqOrder10Cert4006_real_primal_bound (x : Fin lpqOrder10Cert4006.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4006 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4006 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4006 lpqOrder10Cert4006_valid x h

def lpqOrder10Cert4007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11969,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 8, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 5, 6, 6, 8, 0, 6, 0, 0, 0, 7, 5, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 6, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4007_valid : lpqSparseCertificateCheck lpqOrder10Cert4007 = true := by
  decide +kernel

theorem lpqOrder10Cert4007_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4007 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4007_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4007.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4007 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4007 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4007 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4007 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4007 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4007 lpqOrder10Cert4007_semantic_valid) s

theorem lpqOrder10Cert4007_real_primal_bound (x : Fin lpqOrder10Cert4007.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4007 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4007 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4007 lpqOrder10Cert4007_valid x h

def lpqOrder10Cert4008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11984,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 0, 0, 5, 1, 6, 7, 7, 1, 1, 1, 1, 1, 6, 6, 2, 8, 8, 0, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 6, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4008_valid : lpqSparseCertificateCheck lpqOrder10Cert4008 = true := by
  decide +kernel

theorem lpqOrder10Cert4008_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4008 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4008_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4008.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4008 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4008 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4008 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4008 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4008 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4008 lpqOrder10Cert4008_semantic_valid) s

theorem lpqOrder10Cert4008_real_primal_bound (x : Fin lpqOrder10Cert4008.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4008 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4008 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4008 lpqOrder10Cert4008_valid x h

def lpqOrder10Cert4009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 11990,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 8, 0, 0, 0, 0, 0, 5, 1, 7, 7, 8, 1, 0, 1, 1, 0, 6, 7, 2, 6, 8, 0, 2, 2, 2, 2, 6, 7, 6, 3, 8, 0, 3, 3, 3, 0, 8, 8, 8, 8, 4, 0, 0, 0, 4, 4, 5, 5, 6, 6, 8, 5, 0, 0, 0, 0, 6, 5, 6, 6, 8, 0, 6, 0, 0, 0, 7, 7, 7, 7, 8, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 6, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4009_valid : lpqSparseCertificateCheck lpqOrder10Cert4009 = true := by
  decide +kernel

theorem lpqOrder10Cert4009_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4009 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4009_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4009.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4009 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4009 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4009 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4009 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4009 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4009 lpqOrder10Cert4009_semantic_valid) s

theorem lpqOrder10Cert4009_real_primal_bound (x : Fin lpqOrder10Cert4009.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4009 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4009 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4009 lpqOrder10Cert4009_valid x h

def lpqOrder10Cert4010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12008,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 1, 3, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 1, 6, 6, 2, 7, 7, 8, 2, 0, 0, 0, 7, 7, 6, 3, 7, 8, 0, 3, 3, 0, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 6, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 7, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4010_valid : lpqSparseCertificateCheck lpqOrder10Cert4010 = true := by
  decide +kernel

theorem lpqOrder10Cert4010_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4010 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4010_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4010.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4010 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4010 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4010 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4010 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4010 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4010 lpqOrder10Cert4010_semantic_valid) s

theorem lpqOrder10Cert4010_real_primal_bound (x : Fin lpqOrder10Cert4010.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4010 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4010 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4010 lpqOrder10Cert4010_valid x h

def lpqOrder10Cert4011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12011,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 7, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 5, 7, 6, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 3, 9, 5, 6, 9, 9, 0, 0, 0, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4011_valid : lpqSparseCertificateCheck lpqOrder10Cert4011 = true := by
  decide +kernel

theorem lpqOrder10Cert4011_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4011 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4011_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4011.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4011 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4011 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4011 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4011 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4011 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4011 lpqOrder10Cert4011_semantic_valid) s

theorem lpqOrder10Cert4011_real_primal_bound (x : Fin lpqOrder10Cert4011.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4011 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4011 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4011 lpqOrder10Cert4011_valid x h

def lpqOrder10Cert4012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12012,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 7, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 5, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4012_valid : lpqSparseCertificateCheck lpqOrder10Cert4012 = true := by
  decide +kernel

theorem lpqOrder10Cert4012_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4012 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4012_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4012.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4012 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4012 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4012 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4012 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4012 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4012 lpqOrder10Cert4012_semantic_valid) s

theorem lpqOrder10Cert4012_real_primal_bound (x : Fin lpqOrder10Cert4012.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4012 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4012 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4012 lpqOrder10Cert4012_valid x h

def lpqOrder10Cert4013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12013,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 4, 1, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 1, 1, 3, 2, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 0, 7, 7, 7, 8, 4, 9, 0, 4, 4, 0, 9, 9, 9, 6, 7, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 6, 7, 9, 0, 7, 0, 0, 8, 8, 6, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 6, 7, 9, 0, 0, 0, 9],
  demands := [(3, 5), (4, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4013_valid : lpqSparseCertificateCheck lpqOrder10Cert4013 = true := by
  decide +kernel

theorem lpqOrder10Cert4013_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4013 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4013_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4013.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4013 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4013 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4013 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4013 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4013 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4013 lpqOrder10Cert4013_semantic_valid) s

theorem lpqOrder10Cert4013_real_primal_bound (x : Fin lpqOrder10Cert4013.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4013 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4013 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4013 lpqOrder10Cert4013_valid x h

def lpqOrder10Cert4014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12015,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 1, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 1, 0, 6, 5, 6, 6, 7, 0, 6, 0, 2, 0, 7, 5, 7, 6, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 2, 2, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4014_valid : lpqSparseCertificateCheck lpqOrder10Cert4014 = true := by
  decide +kernel

theorem lpqOrder10Cert4014_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4014 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4014_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4014.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4014 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4014 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4014 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4014 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4014 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4014 lpqOrder10Cert4014_semantic_valid) s

theorem lpqOrder10Cert4014_real_primal_bound (x : Fin lpqOrder10Cert4014.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4014 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4014 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4014 lpqOrder10Cert4014_valid x h

def lpqOrder10Cert4015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12022,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 0, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 5, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 6, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4015_valid : lpqSparseCertificateCheck lpqOrder10Cert4015 = true := by
  decide +kernel

theorem lpqOrder10Cert4015_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4015 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4015_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4015.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4015 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4015 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4015 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4015 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4015 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4015 lpqOrder10Cert4015_semantic_valid) s

theorem lpqOrder10Cert4015_real_primal_bound (x : Fin lpqOrder10Cert4015.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4015 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4015 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4015 lpqOrder10Cert4015_valid x h

def lpqOrder10Cert4016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12023,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 0, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 5, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4016_valid : lpqSparseCertificateCheck lpqOrder10Cert4016 = true := by
  decide +kernel

theorem lpqOrder10Cert4016_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4016 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4016_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4016.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4016 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4016 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4016 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4016 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4016 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4016 lpqOrder10Cert4016_semantic_valid) s

theorem lpqOrder10Cert4016_real_primal_bound (x : Fin lpqOrder10Cert4016.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4016 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4016 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4016 lpqOrder10Cert4016_valid x h

def lpqOrder10Cert4017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12028,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 8, 0, 3, 0, 3, 3, 7, 8, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 5, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4017_valid : lpqSparseCertificateCheck lpqOrder10Cert4017 = true := by
  decide +kernel

theorem lpqOrder10Cert4017_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4017 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4017_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4017.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4017 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4017 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4017 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4017 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4017 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4017 lpqOrder10Cert4017_semantic_valid) s

theorem lpqOrder10Cert4017_real_primal_bound (x : Fin lpqOrder10Cert4017.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4017 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4017 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4017 lpqOrder10Cert4017_valid x h

def lpqOrder10Cert4018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12069,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 6, 7, 0, 0, 0, 0, 0, 5, 1, 8, 8, 8, 1, 0, 0, 1, 1, 6, 8, 2, 6, 7, 0, 2, 2, 2, 2, 6, 8, 6, 3, 7, 0, 3, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 6, 7, 5, 0, 0, 0, 0, 6, 5, 6, 6, 7, 0, 6, 0, 0, 0, 7, 5, 7, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4018_valid : lpqSparseCertificateCheck lpqOrder10Cert4018 = true := by
  decide +kernel

theorem lpqOrder10Cert4018_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4018 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4018_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4018.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4018 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4018 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4018 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4018 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4018 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4018 lpqOrder10Cert4018_semantic_valid) s

theorem lpqOrder10Cert4018_real_primal_bound (x : Fin lpqOrder10Cert4018.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4018 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4018 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4018 lpqOrder10Cert4018_valid x h

def lpqOrder10Cert4019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12119,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 6, 7, 7, 0, 0, 0, 1, 0, 5, 1, 6, 8, 8, 1, 1, 0, 1, 1, 6, 6, 2, 7, 7, 0, 2, 2, 2, 0, 7, 8, 7, 3, 7, 0, 0, 3, 3, 3, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 6, 7, 7, 5, 0, 0, 1, 0, 6, 6, 6, 7, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 6, 9, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4019_valid : lpqSparseCertificateCheck lpqOrder10Cert4019 = true := by
  decide +kernel

theorem lpqOrder10Cert4019_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4019 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4019_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4019.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4019 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4019 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4019 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4019 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4019 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4019 lpqOrder10Cert4019_semantic_valid) s

theorem lpqOrder10Cert4019_real_primal_bound (x : Fin lpqOrder10Cert4019.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4019 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4019 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4019 lpqOrder10Cert4019_valid x h

def lpqOrder10Cert4020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12133,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 6), (3, 8), (4, 7), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 4, 4, 1, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 1, 3, 1, 2, 2, 4, 4, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 0, 2, 0, 6, 6, 6, 3, 7, 7, 3, 0, 3, 0, 7, 7, 6, 6, 4, 7, 0, 4, 0, 4, 7, 7, 6, 6, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 7, 7, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ))), (3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((100 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4020_valid : lpqSparseCertificateCheck lpqOrder10Cert4020 = true := by
  decide +kernel

theorem lpqOrder10Cert4020_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4020 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4020_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4020.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4020 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4020 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4020 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4020 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4020 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4020 lpqOrder10Cert4020_semantic_valid) s

theorem lpqOrder10Cert4020_real_primal_bound (x : Fin lpqOrder10Cert4020.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4020 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4020 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4020 lpqOrder10Cert4020_valid x h

def lpqOrder10Cert4021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12135,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 8, 8, 1, 0, 1, 1, 0, 5, 5, 2, 8, 8, 2, 0, 2, 2, 0, 6, 8, 8, 3, 6, 0, 3, 0, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 5, 5, 6, 6, 0, 6, 0, 3, 0, 7, 7, 7, 6, 6, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 3, 1, 8, 3, 9, 5, 5, 9, 9, 0, 0, 0, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4021_valid : lpqSparseCertificateCheck lpqOrder10Cert4021 = true := by
  decide +kernel

theorem lpqOrder10Cert4021_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4021 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4021_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4021.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4021 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4021 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4021 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4021 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4021 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4021 lpqOrder10Cert4021_semantic_valid) s

theorem lpqOrder10Cert4021_real_primal_bound (x : Fin lpqOrder10Cert4021.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4021 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4021 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4021 lpqOrder10Cert4021_valid x h

def lpqOrder10Cert4022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12136,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 8, 8, 1, 0, 1, 1, 0, 5, 5, 2, 8, 8, 2, 0, 2, 2, 0, 6, 8, 8, 3, 6, 0, 3, 0, 3, 3, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 5, 5, 6, 6, 0, 6, 0, 0, 0, 7, 7, 7, 6, 6, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 5, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4022_valid : lpqSparseCertificateCheck lpqOrder10Cert4022 = true := by
  decide +kernel

theorem lpqOrder10Cert4022_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4022 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4022_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4022.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4022 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4022 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4022 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4022 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4022 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4022 lpqOrder10Cert4022_semantic_valid) s

theorem lpqOrder10Cert4022_real_primal_bound (x : Fin lpqOrder10Cert4022.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4022 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4022 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4022 lpqOrder10Cert4022_valid x h

def lpqOrder10Cert4023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12137,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 7, 7, 0, 0, 0, 0, 0, 5, 1, 5, 7, 7, 1, 1, 1, 1, 0, 5, 5, 2, 8, 8, 2, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 5, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 5, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4023_valid : lpqSparseCertificateCheck lpqOrder10Cert4023 = true := by
  decide +kernel

theorem lpqOrder10Cert4023_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4023 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4023_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4023.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4023 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4023 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4023 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4023 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4023 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4023 lpqOrder10Cert4023_semantic_valid) s

theorem lpqOrder10Cert4023_real_primal_bound (x : Fin lpqOrder10Cert4023.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4023 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4023 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4023 lpqOrder10Cert4023_valid x h

def lpqOrder10Cert4024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12140,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 7, 7, 0, 0, 0, 0, 0, 5, 1, 5, 7, 7, 1, 1, 1, 1, 1, 5, 5, 2, 8, 8, 2, 2, 0, 2, 0, 7, 7, 8, 3, 7, 0, 0, 3, 3, 3, 7, 7, 8, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 7, 7, 5, 0, 0, 0, 0, 6, 6, 6, 7, 7, 0, 6, 0, 0, 0, 7, 7, 5, 7, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 5, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4024_valid : lpqSparseCertificateCheck lpqOrder10Cert4024 = true := by
  decide +kernel

theorem lpqOrder10Cert4024_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4024 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4024_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4024.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4024 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4024 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4024 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4024 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4024 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4024 lpqOrder10Cert4024_semantic_valid) s

theorem lpqOrder10Cert4024_real_primal_bound (x : Fin lpqOrder10Cert4024.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4024 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4024 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4024 lpqOrder10Cert4024_valid x h

def lpqOrder10Cert4025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12144,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 4, 2, 1, 3, 3, 1, 2, 2, 2, 4, 0, 2, 3, 1, 1, 3, 2, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 8, 7, 2, 0, 2, 0, 6, 6, 6, 3, 7, 9, 3, 0, 0, 3, 7, 7, 8, 6, 4, 7, 0, 4, 4, 0, 7, 7, 6, 9, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 6, 8, 7, 0, 0, 8, 0, 9, 9, 6, 9, 7, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 4)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4025_valid : lpqSparseCertificateCheck lpqOrder10Cert4025 = true := by
  decide +kernel

theorem lpqOrder10Cert4025_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4025 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4025_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4025.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4025 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4025 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4025 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4025 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4025 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4025 lpqOrder10Cert4025_semantic_valid) s

theorem lpqOrder10Cert4025_real_primal_bound (x : Fin lpqOrder10Cert4025.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4025 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4025 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4025 lpqOrder10Cert4025_valid x h

def lpqOrder10Cert4026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12145,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 1, 0, 5, 1, 5, 7, 8, 1, 0, 1, 1, 0, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 7, 8, 3, 6, 0, 3, 3, 3, 0, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 1, 0, 6, 5, 5, 6, 6, 0, 6, 0, 3, 0, 7, 7, 5, 7, 6, 0, 0, 7, 1, 0, 5, 8, 8, 8, 8, 1, 3, 1, 8, 2, 9, 5, 9, 6, 9, 0, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4026_valid : lpqSparseCertificateCheck lpqOrder10Cert4026 = true := by
  decide +kernel

theorem lpqOrder10Cert4026_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4026 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4026_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4026.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4026 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4026 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4026 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4026 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4026 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4026 lpqOrder10Cert4026_semantic_valid) s

theorem lpqOrder10Cert4026_real_primal_bound (x : Fin lpqOrder10Cert4026.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4026 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4026 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4026 lpqOrder10Cert4026_valid x h

def lpqOrder10Cert4027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12146,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 6, 0, 0, 0, 0, 0, 5, 1, 5, 7, 8, 1, 0, 1, 1, 0, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 7, 8, 3, 6, 0, 3, 3, 3, 0, 6, 8, 8, 6, 4, 0, 4, 0, 4, 4, 5, 5, 5, 6, 6, 5, 0, 0, 0, 0, 6, 5, 5, 6, 6, 0, 6, 0, 0, 0, 7, 7, 5, 7, 6, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 6, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4027_valid : lpqSparseCertificateCheck lpqOrder10Cert4027 = true := by
  decide +kernel

theorem lpqOrder10Cert4027_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4027 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4027_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4027.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4027 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4027 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4027 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4027 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4027 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4027 lpqOrder10Cert4027_semantic_valid) s

theorem lpqOrder10Cert4027_real_primal_bound (x : Fin lpqOrder10Cert4027.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4027 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4027 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4027 lpqOrder10Cert4027_valid x h

def lpqOrder10Cert4028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12147,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 0, 5, 5, 2, 8, 7, 2, 0, 2, 2, 0, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 5, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4028_valid : lpqSparseCertificateCheck lpqOrder10Cert4028 = true := by
  decide +kernel

theorem lpqOrder10Cert4028_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4028 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4028_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4028.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4028 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4028 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4028 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4028 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4028 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4028 lpqOrder10Cert4028_semantic_valid) s

theorem lpqOrder10Cert4028_real_primal_bound (x : Fin lpqOrder10Cert4028.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4028 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4028 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4028 lpqOrder10Cert4028_valid x h

def lpqOrder10Cert4029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12148,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 1, 5, 5, 2, 8, 7, 2, 0, 2, 2, 0, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 7, 7, 7, 8, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 7, 7, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 9, 5, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4029_valid : lpqSparseCertificateCheck lpqOrder10Cert4029 = true := by
  decide +kernel

theorem lpqOrder10Cert4029_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4029 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4029_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4029.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4029 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4029 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4029 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4029 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4029 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4029 lpqOrder10Cert4029_semantic_valid) s

theorem lpqOrder10Cert4029_real_primal_bound (x : Fin lpqOrder10Cert4029.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4029 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4029 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4029 lpqOrder10Cert4029_valid x h

def lpqOrder10Cert4030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12167,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 5), (1, 6), (1, 8), (1, 9), (2, 5), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 1, 1, 3, 1, 1, 2, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 1, 0, 5, 1, 5, 6, 8, 1, 1, 0, 1, 1, 5, 5, 2, 7, 7, 2, 0, 2, 2, 0, 6, 6, 7, 3, 7, 0, 3, 3, 3, 0, 7, 8, 7, 7, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 1, 0, 6, 6, 5, 6, 7, 0, 6, 0, 1, 0, 7, 5, 7, 7, 7, 0, 0, 7, 2, 0, 5, 8, 8, 8, 8, 1, 1, 2, 8, 1, 9, 9, 5, 6, 9, 0, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4030_valid : lpqSparseCertificateCheck lpqOrder10Cert4030 = true := by
  decide +kernel

theorem lpqOrder10Cert4030_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4030 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4030_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4030.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4030 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4030 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4030 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4030 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4030 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4030 lpqOrder10Cert4030_semantic_valid) s

theorem lpqOrder10Cert4030_real_primal_bound (x : Fin lpqOrder10Cert4030.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4030 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4030 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4030 lpqOrder10Cert4030_valid x h

def lpqOrder10Cert4031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 12168,
  edges := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 5), (1, 6), (1, 7), (1, 8), (2, 5), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 1, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 5, 5, 6, 7, 0, 0, 0, 0, 0, 5, 1, 5, 6, 7, 1, 1, 1, 1, 0, 5, 5, 2, 8, 8, 2, 0, 0, 2, 2, 6, 6, 8, 3, 8, 0, 3, 0, 3, 3, 7, 7, 8, 8, 4, 0, 0, 4, 4, 4, 5, 5, 5, 6, 7, 5, 0, 0, 0, 0, 6, 6, 5, 6, 7, 0, 6, 0, 0, 0, 7, 7, 5, 6, 7, 0, 0, 7, 0, 0, 8, 8, 8, 8, 8, 0, 0, 0, 8, 0, 9, 5, 9, 9, 9, 0, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert4031_valid : lpqSparseCertificateCheck lpqOrder10Cert4031 = true := by
  decide +kernel

theorem lpqOrder10Cert4031_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert4031 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert4031_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert4031.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4031 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert4031 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert4031 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert4031 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert4031 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert4031 lpqOrder10Cert4031_semantic_valid) s

theorem lpqOrder10Cert4031_real_primal_bound (x : Fin lpqOrder10Cert4031.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert4031 x) :
    lpqSparsePrimalObjective lpqOrder10Cert4031 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert4031 lpqOrder10Cert4031_valid x h

end Erdos23
