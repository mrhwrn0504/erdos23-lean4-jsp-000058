module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1968 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4851,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 5, 5, 3, 1, 4, 4, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 4, 2, 0, 3, 3, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 1, 6, 6, 7, 7, 2, 8, 8, 8, 0, 2, 6, 6, 6, 6, 7, 3, 8, 8, 8, 0, 3, 3, 6, 6, 7, 8, 4, 8, 8, 0, 4, 4, 6, 6, 7, 8, 8, 5, 8, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 0, 7, 6, 6, 6, 6, 7, 8, 8, 8, 8, 0, 8, 3, 6, 6, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1968_valid : lpqSparseCertificateCheck lpqOrder10Cert1968 = true := by
  decide +kernel

theorem lpqOrder10Cert1968_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1968 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1968_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1968.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1968 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1968 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1968 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1968 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1968 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1968 lpqOrder10Cert1968_semantic_valid) s

theorem lpqOrder10Cert1968_real_primal_bound (x : Fin lpqOrder10Cert1968.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1968 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1968 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1968 lpqOrder10Cert1968_valid x h

def lpqOrder10Cert1969 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4852,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 4, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 2, 4, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 4, 4, 4, 1, 1, 1, 3, 3, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 6, 3, 6, 1, 6, 8, 8, 8, 1, 1, 6, 3, 6, 6, 2, 8, 8, 8, 2, 2, 6, 3, 6, 6, 6, 3, 8, 8, 8, 8, 3, 3, 6, 6, 6, 8, 4, 8, 8, 8, 4, 4, 6, 6, 6, 8, 8, 5, 8, 8, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 6, 3, 7, 7, 7, 8, 8, 8, 0, 7, 7, 3, 6, 6, 6, 8, 8, 8, 8, 8, 8, 3, 6, 6, 6, 9, 9, 9, 8, 8, 3, 9],
  demands := [(0, 9), (1, 9), (2, 9)],
  weights := [25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1969_valid : lpqSparseCertificateCheck lpqOrder10Cert1969 = true := by
  decide +kernel

theorem lpqOrder10Cert1969_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1969 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1969_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1969.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1969 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1969 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1969 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1969 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1969 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1969 lpqOrder10Cert1969_semantic_valid) s

theorem lpqOrder10Cert1969_real_primal_bound (x : Fin lpqOrder10Cert1969.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1969 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1969 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1969 lpqOrder10Cert1969_valid x h

def lpqOrder10Cert1970 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4853,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (5, 7)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 1, 2, 2, 0, 4, 6, 6, 1, 5, 3, 3, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 4, 4, 6, 2, 0, 2, 5, 1, 3, 3, 4, 4, 6, 2, 2, 0, 5, 1, 3, 3, 1, 1, 1, 3, 5, 5, 0, 4, 2, 2, 3, 3, 5, 1, 1, 1, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 7, 7, 0, 3, 0, 0, 6, 1, 6, 8, 7, 7, 1, 3, 1, 1, 6, 6, 2, 8, 7, 7, 2, 3, 0, 0, 8, 8, 6, 3, 7, 7, 0, 3, 3, 3, 8, 8, 6, 7, 4, 7, 0, 4, 3, 3, 8, 8, 6, 7, 7, 5, 0, 5, 3, 3, 6, 6, 6, 8, 7, 7, 6, 3, 0, 0, 8, 8, 6, 7, 7, 7, 0, 7, 3, 3, 8, 8, 6, 8, 7, 7, 0, 3, 8, 0, 9, 9, 6, 9, 7, 7, 0, 3, 0, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (88, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1970_valid : lpqSparseCertificateCheck lpqOrder10Cert1970 = true := by
  decide +kernel

theorem lpqOrder10Cert1970_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1970 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1970_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1970.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1970 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1970 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1970 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1970 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1970 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1970 lpqOrder10Cert1970_semantic_valid) s

theorem lpqOrder10Cert1970_real_primal_bound (x : Fin lpqOrder10Cert1970.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1970 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1970 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1970 lpqOrder10Cert1970_valid x h

def lpqOrder10Cert1971 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4854,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 4, 4, 3, 1, 1, 3, 4, 4, 2, 4, 0, 2, 3, 5, 3, 1, 4, 4, 2, 4, 2, 0, 3, 5, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 2, 6, 1, 6, 7, 9, 9, 1, 1, 1, 2, 6, 6, 2, 8, 9, 9, 2, 0, 2, 2, 7, 7, 8, 3, 9, 9, 0, 3, 3, 2, 6, 6, 9, 8, 4, 9, 2, 0, 2, 4, 6, 6, 9, 8, 9, 5, 2, 0, 2, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 2, 7, 7, 6, 7, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 2, 6, 6, 9, 8, 9, 9, 2, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1971_valid : lpqSparseCertificateCheck lpqOrder10Cert1971 = true := by
  decide +kernel

theorem lpqOrder10Cert1971_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1971 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1971_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1971.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1971 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1971 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1971 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1971 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1971 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1971 lpqOrder10Cert1971_semantic_valid) s

theorem lpqOrder10Cert1971_real_primal_bound (x : Fin lpqOrder10Cert1971.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1971 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1971 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1971 lpqOrder10Cert1971_valid x h

def lpqOrder10Cert1972 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4855,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 4, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 3, 6, 1, 6, 7, 8, 9, 1, 1, 1, 3, 6, 6, 2, 7, 8, 9, 2, 0, 2, 4, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 7, 7, 8, 9, 9, 5, 0, 3, 4, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 3, 7, 7, 6, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 7, 8, 9, 0, 0, 8, 4, 7, 7, 8, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 5), (1, 5), (2, 3), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1972_valid : lpqSparseCertificateCheck lpqOrder10Cert1972 = true := by
  decide +kernel

theorem lpqOrder10Cert1972_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1972 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1972_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1972.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1972 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1972 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1972 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1972 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1972 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1972 lpqOrder10Cert1972_semantic_valid) s

theorem lpqOrder10Cert1972_real_primal_bound (x : Fin lpqOrder10Cert1972.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1972 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1972 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1972 lpqOrder10Cert1972_valid x h

def lpqOrder10Cert1973 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4856,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 6, 3, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 4, 4, 2, 6, 2, 0, 3, 5, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 5, 2, 0, 2, 4, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 1, 2, 6, 6, 2, 7, 8, 9, 2, 0, 2, 2, 7, 7, 6, 3, 8, 9, 0, 3, 0, 2, 8, 8, 8, 7, 4, 9, 0, 0, 4, 4, 6, 6, 9, 7, 9, 5, 2, 0, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 7, 8, 9, 0, 0, 8, 2, 6, 6, 9, 7, 9, 9, 2, 0, 2, 9],
  demands := [(0, 5), (1, 5), (2, 3), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(4, ((24 : ℚ) / (1 : ℚ))), (280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1973_valid : lpqSparseCertificateCheck lpqOrder10Cert1973 = true := by
  decide +kernel

theorem lpqOrder10Cert1973_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1973 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1973_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1973.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1973 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1973 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1973 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1973 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1973 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1973 lpqOrder10Cert1973_semantic_valid) s

theorem lpqOrder10Cert1973_real_primal_bound (x : Fin lpqOrder10Cert1973.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1973 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1973 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1973 lpqOrder10Cert1973_valid x h

def lpqOrder10Cert1974 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4857,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 3, 5, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 5, 2, 0, 2, 4, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 0, 2, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 2, 8, 6, 8, 8, 4, 9, 0, 0, 4, 4, 6, 6, 9, 8, 9, 5, 2, 0, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 2, 8, 6, 8, 8, 8, 9, 0, 0, 8, 2, 6, 6, 9, 8, 9, 9, 2, 0, 2, 9],
  demands := [(0, 5), (1, 4), (1, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1974_valid : lpqSparseCertificateCheck lpqOrder10Cert1974 = true := by
  decide +kernel

theorem lpqOrder10Cert1974_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1974 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1974_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1974.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1974 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1974 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1974 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1974 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1974 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1974 lpqOrder10Cert1974_semantic_valid) s

theorem lpqOrder10Cert1974_real_primal_bound (x : Fin lpqOrder10Cert1974.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1974 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1974 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1974 lpqOrder10Cert1974_valid x h

def lpqOrder10Cert1975 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4858,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 4, 2, 0, 3, 5, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 2, 6, 1, 6, 7, 8, 9, 1, 1, 1, 2, 6, 6, 2, 8, 8, 9, 2, 0, 2, 2, 7, 7, 8, 3, 8, 9, 0, 3, 3, 2, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 6, 6, 9, 8, 9, 5, 2, 0, 2, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 2, 7, 7, 6, 7, 8, 9, 0, 7, 0, 2, 8, 8, 8, 8, 8, 9, 0, 0, 8, 2, 6, 6, 9, 8, 9, 9, 2, 0, 2, 9],
  demands := [(0, 5), (1, 5), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1975_valid : lpqSparseCertificateCheck lpqOrder10Cert1975 = true := by
  decide +kernel

theorem lpqOrder10Cert1975_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1975 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1975_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1975.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1975 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1975 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1975 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1975 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1975 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1975 lpqOrder10Cert1975_semantic_valid) s

theorem lpqOrder10Cert1975_real_primal_bound (x : Fin lpqOrder10Cert1975.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1975 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1975 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1975 lpqOrder10Cert1975_valid x h

def lpqOrder10Cert1976 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4859,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 4, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 7, 9, 9, 2, 0, 0, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 2, 8, 8, 9, 7, 4, 8, 0, 0, 4, 4, 8, 8, 9, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 2, 8, 8, 6, 7, 8, 8, 0, 0, 8, 4, 6, 6, 9, 7, 9, 9, 2, 0, 4, 9],
  demands := [(2, 3), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1976_valid : lpqSparseCertificateCheck lpqOrder10Cert1976 = true := by
  decide +kernel

theorem lpqOrder10Cert1976_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1976 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1976_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1976.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1976 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1976 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1976 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1976 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1976 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1976 lpqOrder10Cert1976_semantic_valid) s

theorem lpqOrder10Cert1976_real_primal_bound (x : Fin lpqOrder10Cert1976.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1976 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1976 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1976 lpqOrder10Cert1976_valid x h

def lpqOrder10Cert1977 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4860,
  edges := [(0, 6), (0, 8), (1, 6), (1, 8), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 3, 1, 3, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 3, 1, 2, 2, 4, 0, 2, 2, 3, 1, 1, 3, 4, 4, 2, 2, 0, 2, 3, 1, 3, 1, 4, 4, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 3, 3, 3, 1, 1, 1, 4, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 4, 3, 3, 1, 3, 1, 1, 2, 2, 4, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 3, 0, 2, 6, 1, 6, 8, 9, 9, 1, 3, 1, 2, 6, 6, 2, 8, 9, 9, 2, 4, 0, 2, 8, 8, 9, 3, 7, 7, 0, 3, 3, 4, 8, 8, 9, 7, 4, 7, 2, 4, 3, 4, 8, 8, 9, 7, 7, 5, 2, 5, 3, 5, 6, 6, 6, 8, 9, 9, 6, 3, 0, 2, 8, 8, 9, 7, 7, 7, 0, 7, 3, 4, 8, 8, 6, 8, 7, 7, 0, 3, 8, 2, 6, 6, 9, 7, 9, 9, 2, 4, 0, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 3), (6, 7), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(346, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1977_valid : lpqSparseCertificateCheck lpqOrder10Cert1977 = true := by
  decide +kernel

theorem lpqOrder10Cert1977_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1977 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1977_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1977.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1977 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1977 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1977 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1977 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1977 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1977 lpqOrder10Cert1977_semantic_valid) s

theorem lpqOrder10Cert1977_real_primal_bound (x : Fin lpqOrder10Cert1977.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1977 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1977 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1977 lpqOrder10Cert1977_valid x h

def lpqOrder10Cert1978 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4861,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 3, 6, 1, 6, 7, 8, 8, 1, 1, 0, 3, 6, 6, 2, 7, 8, 8, 2, 0, 2, 4, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 6, 8, 9, 4, 8, 0, 0, 4, 4, 8, 6, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 3, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 6, 8, 7, 8, 8, 0, 0, 8, 4, 7, 7, 8, 9, 9, 9, 0, 3, 4, 9],
  demands := [(1, 4), (1, 5), (2, 3), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1978_valid : lpqSparseCertificateCheck lpqOrder10Cert1978 = true := by
  decide +kernel

theorem lpqOrder10Cert1978_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1978 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1978_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1978.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1978 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1978 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1978 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1978 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1978 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1978 lpqOrder10Cert1978_semantic_valid) s

theorem lpqOrder10Cert1978_real_primal_bound (x : Fin lpqOrder10Cert1978.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1978 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1978 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1978 lpqOrder10Cert1978_valid x h

def lpqOrder10Cert1979 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4862,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 3, 6, 1, 6, 7, 8, 8, 1, 1, 1, 3, 6, 6, 2, 7, 8, 8, 2, 0, 2, 4, 7, 7, 6, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 3, 7, 7, 6, 7, 8, 8, 0, 7, 0, 3, 8, 8, 8, 7, 8, 8, 0, 0, 8, 4, 7, 7, 8, 9, 9, 9, 0, 3, 4, 9],
  demands := [(2, 3), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1979_valid : lpqSparseCertificateCheck lpqOrder10Cert1979 = true := by
  decide +kernel

theorem lpqOrder10Cert1979_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1979 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1979_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1979.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1979 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1979 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1979 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1979 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1979 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1979 lpqOrder10Cert1979_semantic_valid) s

theorem lpqOrder10Cert1979_real_primal_bound (x : Fin lpqOrder10Cert1979.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1979 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1979 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1979 lpqOrder10Cert1979_valid x h

def lpqOrder10Cert1980 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4863,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 5, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 4, 1, 3, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 0, 2, 6, 6, 2, 7, 8, 8, 2, 0, 2, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 2, 8, 6, 8, 7, 4, 8, 0, 0, 4, 4, 8, 6, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 7, 8, 8, 0, 0, 8, 2, 6, 6, 9, 7, 9, 9, 2, 0, 2, 9],
  demands := [(1, 4), (1, 5), (2, 3), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(69, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1980_valid : lpqSparseCertificateCheck lpqOrder10Cert1980 = true := by
  decide +kernel

theorem lpqOrder10Cert1980_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1980 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1980_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1980.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1980 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1980 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1980 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1980 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1980 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1980 lpqOrder10Cert1980_semantic_valid) s

theorem lpqOrder10Cert1980_real_primal_bound (x : Fin lpqOrder10Cert1980.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1980 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1980 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1980 lpqOrder10Cert1980_valid x h

def lpqOrder10Cert1981 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4864,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 2, 2, 1, 3, 1, 1, 2, 2, 4, 0, 4, 4, 3, 1, 3, 5, 2, 2, 2, 4, 0, 2, 3, 3, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 4, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 1, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 7, 8, 8, 2, 0, 2, 2, 7, 7, 6, 3, 8, 8, 0, 3, 0, 2, 8, 8, 8, 7, 4, 8, 0, 0, 4, 4, 8, 8, 8, 7, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 7, 8, 8, 0, 0, 8, 2, 6, 6, 9, 7, 9, 9, 2, 0, 2, 9],
  demands := [(2, 3), (3, 4), (3, 5), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1981_valid : lpqSparseCertificateCheck lpqOrder10Cert1981 = true := by
  decide +kernel

theorem lpqOrder10Cert1981_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1981 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1981_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1981.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1981 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1981 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1981 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1981 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1981 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1981 lpqOrder10Cert1981_semantic_valid) s

theorem lpqOrder10Cert1981_real_primal_bound (x : Fin lpqOrder10Cert1981.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1981 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1981 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1981 lpqOrder10Cert1981_valid x h

def lpqOrder10Cert1982 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4865,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 4, 4, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 4, 3, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 2, 2, 6, 1, 6, 7, 8, 8, 1, 1, 2, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 2, 6, 6, 8, 8, 4, 8, 2, 3, 4, 4, 6, 6, 8, 8, 8, 5, 2, 3, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 2, 2, 7, 7, 6, 7, 8, 8, 0, 7, 3, 2, 6, 6, 8, 8, 8, 8, 2, 3, 8, 2, 6, 6, 9, 8, 9, 9, 2, 0, 2, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(410, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1982_valid : lpqSparseCertificateCheck lpqOrder10Cert1982 = true := by
  decide +kernel

theorem lpqOrder10Cert1982_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1982 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1982_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1982.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1982 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1982 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1982 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1982 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1982 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1982 lpqOrder10Cert1982_semantic_valid) s

theorem lpqOrder10Cert1982_real_primal_bound (x : Fin lpqOrder10Cert1982.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1982 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1982 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1982 lpqOrder10Cert1982_valid x h

def lpqOrder10Cert1983 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4866,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 4, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 0, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 2, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 2, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 6, 9, 8, 9, 9, 2, 0, 2, 9],
  demands := [(1, 4), (1, 5), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1983_valid : lpqSparseCertificateCheck lpqOrder10Cert1983 = true := by
  decide +kernel

theorem lpqOrder10Cert1983_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1983 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1983_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1983.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1983 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1983 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1983 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1983 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1983 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1983 lpqOrder10Cert1983_semantic_valid) s

theorem lpqOrder10Cert1983_real_primal_bound (x : Fin lpqOrder10Cert1983.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1983 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1983 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1983 lpqOrder10Cert1983_valid x h

def lpqOrder10Cert1984 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4867,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 3, 3, 2, 0, 2, 4, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 3, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 8, 8, 8, 2, 0, 2, 2, 7, 7, 8, 3, 8, 8, 0, 3, 3, 2, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 6, 7, 8, 8, 0, 7, 0, 2, 8, 8, 8, 8, 8, 8, 0, 0, 8, 2, 6, 6, 9, 8, 9, 9, 2, 0, 2, 9],
  demands := [(7, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1984_valid : lpqSparseCertificateCheck lpqOrder10Cert1984 = true := by
  decide +kernel

theorem lpqOrder10Cert1984_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1984 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1984_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1984.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1984 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1984 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1984 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1984 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1984 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1984 lpqOrder10Cert1984_semantic_valid) s

theorem lpqOrder10Cert1984_real_primal_bound (x : Fin lpqOrder10Cert1984.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1984 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1984 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1984 lpqOrder10Cert1984_valid x h

def lpqOrder10Cert1985 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4871,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 4, 4, 4, 2, 0, 2, 5, 3, 3, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 5, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 9, 9, 0, 0, 0, 3, 6, 1, 6, 7, 9, 9, 1, 1, 1, 3, 6, 6, 2, 7, 9, 9, 2, 2, 2, 3, 7, 7, 7, 3, 9, 9, 0, 3, 3, 3, 7, 7, 7, 9, 4, 9, 0, 3, 3, 4, 7, 7, 7, 9, 9, 5, 0, 3, 3, 5, 6, 6, 6, 7, 9, 9, 6, 0, 0, 3, 7, 7, 7, 7, 9, 9, 0, 7, 0, 3, 8, 8, 8, 8, 9, 9, 0, 0, 8, 3, 7, 7, 7, 9, 9, 9, 0, 3, 3, 9],
  demands := [(0, 4), (0, 5), (1, 4), (1, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1985_valid : lpqSparseCertificateCheck lpqOrder10Cert1985 = true := by
  decide +kernel

theorem lpqOrder10Cert1985_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1985 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1985_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1985.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1985 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1985 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1985 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1985 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1985 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1985 lpqOrder10Cert1985_semantic_valid) s

theorem lpqOrder10Cert1985_real_primal_bound (x : Fin lpqOrder10Cert1985.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1985 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1985 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1985 lpqOrder10Cert1985_valid x h

def lpqOrder10Cert1986 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4872,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 3, 6, 1, 6, 7, 8, 9, 1, 1, 1, 3, 6, 6, 2, 7, 8, 9, 2, 2, 2, 3, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 9, 0, 0, 4, 4, 7, 7, 7, 9, 9, 5, 0, 3, 4, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 3, 7, 7, 7, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 7, 8, 9, 0, 0, 8, 4, 7, 7, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1986_valid : lpqSparseCertificateCheck lpqOrder10Cert1986 = true := by
  decide +kernel

theorem lpqOrder10Cert1986_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1986 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1986_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1986.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1986 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1986 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1986 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1986 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1986 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1986 lpqOrder10Cert1986_semantic_valid) s

theorem lpqOrder10Cert1986_real_primal_bound (x : Fin lpqOrder10Cert1986.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1986 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1986 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1986 lpqOrder10Cert1986_valid x h

def lpqOrder10Cert1987 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4873,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 3, 6, 1, 6, 7, 8, 9, 1, 1, 1, 3, 6, 6, 2, 7, 8, 9, 2, 2, 2, 3, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 7, 7, 7, 9, 9, 5, 0, 3, 3, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 3, 7, 7, 7, 7, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 7, 7, 7, 9, 9, 9, 0, 3, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1987_valid : lpqSparseCertificateCheck lpqOrder10Cert1987 = true := by
  decide +kernel

theorem lpqOrder10Cert1987_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1987 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1987_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1987.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1987 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1987 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1987 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1987 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1987 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1987 lpqOrder10Cert1987_semantic_valid) s

theorem lpqOrder10Cert1987_real_primal_bound (x : Fin lpqOrder10Cert1987.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1987 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1987 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1987 lpqOrder10Cert1987_valid x h

def lpqOrder10Cert1988 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4874,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 4, 4, 2, 1, 3, 1, 3, 2, 2, 4, 0, 2, 2, 3, 1, 3, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 3, 6, 1, 6, 7, 7, 8, 1, 1, 1, 3, 6, 6, 2, 7, 7, 8, 2, 0, 2, 5, 7, 7, 6, 3, 7, 9, 0, 3, 0, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 9, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 3, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 7, 7, 8, 0, 0, 8, 5, 7, 7, 8, 9, 9, 9, 0, 3, 5, 9],
  demands := [(2, 3), (2, 4), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1988_valid : lpqSparseCertificateCheck lpqOrder10Cert1988 = true := by
  decide +kernel

theorem lpqOrder10Cert1988_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1988 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1988_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1988.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1988 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1988 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1988 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1988 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1988 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1988 lpqOrder10Cert1988_semantic_valid) s

theorem lpqOrder10Cert1988_real_primal_bound (x : Fin lpqOrder10Cert1988.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1988 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1988 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1988 lpqOrder10Cert1988_valid x h

def lpqOrder10Cert1989 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4875,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 3, 6, 1, 6, 7, 8, 8, 1, 1, 1, 3, 6, 6, 2, 7, 8, 8, 2, 2, 2, 3, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 3, 7, 7, 7, 7, 8, 8, 0, 7, 0, 3, 8, 8, 8, 7, 8, 8, 0, 0, 8, 4, 7, 7, 7, 9, 9, 9, 0, 3, 4, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1989_valid : lpqSparseCertificateCheck lpqOrder10Cert1989 = true := by
  decide +kernel

theorem lpqOrder10Cert1989_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1989 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1989_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1989.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1989 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1989 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1989 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1989 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1989 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1989 lpqOrder10Cert1989_semantic_valid) s

theorem lpqOrder10Cert1989_real_primal_bound (x : Fin lpqOrder10Cert1989.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1989 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1989 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1989 lpqOrder10Cert1989_valid x h

def lpqOrder10Cert1990 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4876,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 4, 4, 2, 0, 2, 3, 1, 3, 1, 2, 4, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 3, 3, 3, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 9, 9, 0, 3, 0, 0, 6, 1, 6, 8, 9, 9, 1, 3, 1, 0, 6, 6, 2, 8, 9, 9, 2, 3, 2, 0, 8, 8, 8, 3, 7, 7, 0, 3, 3, 3, 9, 8, 8, 7, 4, 7, 0, 4, 3, 4, 9, 8, 8, 7, 7, 5, 0, 5, 3, 5, 6, 6, 6, 8, 9, 9, 6, 3, 0, 0, 8, 8, 8, 7, 7, 7, 0, 7, 3, 3, 8, 8, 8, 8, 9, 9, 0, 3, 8, 0, 9, 6, 6, 9, 9, 9, 0, 3, 0, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(348, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1990_valid : lpqSparseCertificateCheck lpqOrder10Cert1990 = true := by
  decide +kernel

theorem lpqOrder10Cert1990_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1990 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1990_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1990.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1990 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1990 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1990 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1990 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1990 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1990 lpqOrder10Cert1990_semantic_valid) s

theorem lpqOrder10Cert1990_real_primal_bound (x : Fin lpqOrder10Cert1990.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1990 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1990 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1990 lpqOrder10Cert1990_valid x h

def lpqOrder10Cert1991 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4877,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 3, 6, 1, 6, 7, 8, 8, 1, 1, 1, 3, 6, 6, 2, 7, 8, 8, 2, 2, 0, 3, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 3, 7, 7, 7, 7, 8, 8, 0, 7, 0, 3, 8, 8, 6, 8, 8, 8, 0, 0, 8, 3, 7, 7, 7, 9, 9, 9, 0, 3, 3, 9],
  demands := [(2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1991_valid : lpqSparseCertificateCheck lpqOrder10Cert1991 = true := by
  decide +kernel

theorem lpqOrder10Cert1991_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1991 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1991_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1991.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1991 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1991 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1991 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1991 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1991 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1991 lpqOrder10Cert1991_semantic_valid) s

theorem lpqOrder10Cert1991_real_primal_bound (x : Fin lpqOrder10Cert1991.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1991 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1991 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1991 lpqOrder10Cert1991_valid x h

def lpqOrder10Cert1992 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4878,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 3, 6, 1, 6, 7, 8, 8, 1, 1, 1, 3, 6, 6, 2, 7, 8, 8, 2, 2, 2, 3, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 3, 7, 7, 7, 7, 8, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 3, 7, 7, 7, 9, 9, 9, 0, 3, 3, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1992_valid : lpqSparseCertificateCheck lpqOrder10Cert1992 = true := by
  decide +kernel

theorem lpqOrder10Cert1992_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1992 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1992_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1992.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1992 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1992 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1992 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1992 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1992 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1992 lpqOrder10Cert1992_semantic_valid) s

theorem lpqOrder10Cert1992_real_primal_bound (x : Fin lpqOrder10Cert1992.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1992 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1992 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1992 lpqOrder10Cert1992_valid x h

def lpqOrder10Cert1993 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4881,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 3, 6, 1, 6, 7, 7, 9, 1, 1, 1, 3, 6, 6, 2, 8, 7, 9, 2, 0, 2, 3, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 7, 7, 8, 9, 9, 5, 0, 3, 3, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 3, 7, 7, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 7, 9, 0, 0, 8, 3, 7, 7, 8, 9, 9, 9, 0, 3, 3, 9],
  demands := [(0, 5), (1, 5), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1993_valid : lpqSparseCertificateCheck lpqOrder10Cert1993 = true := by
  decide +kernel

theorem lpqOrder10Cert1993_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1993 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1993_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1993.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1993 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1993 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1993 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1993 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1993 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1993 lpqOrder10Cert1993_semantic_valid) s

theorem lpqOrder10Cert1993_real_primal_bound (x : Fin lpqOrder10Cert1993.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1993 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1993 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1993 lpqOrder10Cert1993_valid x h

def lpqOrder10Cert1994 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4882,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 6, 1, 3, 3, 5, 2, 2, 4, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 1, 1, 4, 4, 6, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 5, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 3, 6, 1, 6, 7, 7, 9, 1, 1, 1, 3, 6, 6, 2, 7, 7, 9, 2, 0, 0, 3, 7, 7, 6, 3, 7, 9, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 4, 4, 7, 7, 6, 9, 9, 5, 0, 3, 3, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 3, 7, 7, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 6, 8, 8, 9, 0, 0, 8, 3, 7, 7, 6, 9, 9, 9, 0, 3, 3, 9],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25, 49, 25],
  dualCuts := [(2, ((49 : ℚ) / (2 : ℚ))), (16, ((49 : ℚ) / (2 : ℚ))), (18, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1994_valid : lpqSparseCertificateCheck lpqOrder10Cert1994 = true := by
  decide +kernel

theorem lpqOrder10Cert1994_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1994 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1994_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1994.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1994 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1994 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1994 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1994 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1994 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1994 lpqOrder10Cert1994_semantic_valid) s

theorem lpqOrder10Cert1994_real_primal_bound (x : Fin lpqOrder10Cert1994.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1994 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1994 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1994 lpqOrder10Cert1994_valid x h

def lpqOrder10Cert1995 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4883,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 3, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 3, 6, 1, 6, 7, 7, 9, 1, 1, 0, 3, 6, 6, 2, 8, 8, 9, 2, 0, 2, 3, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 7, 7, 8, 9, 9, 5, 0, 3, 3, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 3, 7, 7, 6, 7, 7, 9, 0, 7, 0, 3, 8, 6, 8, 8, 8, 9, 0, 0, 8, 3, 7, 7, 8, 9, 9, 9, 0, 3, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1995_valid : lpqSparseCertificateCheck lpqOrder10Cert1995 = true := by
  decide +kernel

theorem lpqOrder10Cert1995_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1995 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1995_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1995.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1995 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1995 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1995 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1995 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1995 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1995 lpqOrder10Cert1995_semantic_valid) s

theorem lpqOrder10Cert1995_real_primal_bound (x : Fin lpqOrder10Cert1995.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1995 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1995 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1995 lpqOrder10Cert1995_valid x h

def lpqOrder10Cert1996 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4884,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 3, 6, 1, 6, 7, 7, 9, 1, 1, 1, 3, 6, 6, 2, 8, 8, 9, 2, 0, 2, 3, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 7, 7, 8, 9, 9, 5, 0, 3, 3, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 3, 7, 7, 6, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 7, 7, 8, 9, 9, 9, 0, 3, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1996_valid : lpqSparseCertificateCheck lpqOrder10Cert1996 = true := by
  decide +kernel

theorem lpqOrder10Cert1996_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1996 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1996_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1996.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1996 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1996 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1996 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1996 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1996 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1996 lpqOrder10Cert1996_semantic_valid) s

theorem lpqOrder10Cert1996_real_primal_bound (x : Fin lpqOrder10Cert1996.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1996 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1996 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1996 lpqOrder10Cert1996_valid x h

def lpqOrder10Cert1997 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4885,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 3, 3, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 3, 6, 1, 6, 7, 7, 8, 1, 1, 0, 3, 6, 6, 2, 8, 7, 8, 2, 0, 2, 3, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 6, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 3, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 6, 8, 8, 7, 8, 0, 0, 8, 3, 7, 7, 8, 9, 9, 9, 0, 3, 3, 9],
  demands := [(1, 5), (2, 4), (6, 9)],
  weights := [25, 25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1997_valid : lpqSparseCertificateCheck lpqOrder10Cert1997 = true := by
  decide +kernel

theorem lpqOrder10Cert1997_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1997 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1997_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1997.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1997 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1997 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1997 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1997 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1997 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1997 lpqOrder10Cert1997_semantic_valid) s

theorem lpqOrder10Cert1997_real_primal_bound (x : Fin lpqOrder10Cert1997.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1997 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1997 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1997 lpqOrder10Cert1997_valid x h

def lpqOrder10Cert1998 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4886,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 3, 6, 1, 6, 7, 7, 8, 1, 1, 1, 3, 6, 6, 2, 8, 7, 8, 2, 0, 2, 3, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 3, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 8, 7, 8, 0, 0, 8, 3, 7, 7, 8, 9, 9, 9, 0, 3, 3, 9],
  demands := [(2, 4), (6, 9)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1998_valid : lpqSparseCertificateCheck lpqOrder10Cert1998 = true := by
  decide +kernel

theorem lpqOrder10Cert1998_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1998 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1998_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1998.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1998 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1998 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1998 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1998 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1998 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1998 lpqOrder10Cert1998_semantic_valid) s

theorem lpqOrder10Cert1998_real_primal_bound (x : Fin lpqOrder10Cert1998.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1998 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1998 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1998 lpqOrder10Cert1998_valid x h

def lpqOrder10Cert1999 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4887,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 3, 6, 1, 6, 7, 7, 8, 1, 1, 1, 3, 6, 6, 2, 8, 8, 8, 2, 0, 2, 3, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 8, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 3, 7, 7, 6, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 3, 7, 7, 8, 9, 9, 9, 0, 3, 3, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1999_valid : lpqSparseCertificateCheck lpqOrder10Cert1999 = true := by
  decide +kernel

theorem lpqOrder10Cert1999_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1999 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1999_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1999.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1999 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1999 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1999 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1999 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1999 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1999 lpqOrder10Cert1999_semantic_valid) s

theorem lpqOrder10Cert1999_real_primal_bound (x : Fin lpqOrder10Cert1999.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1999 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1999 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1999 lpqOrder10Cert1999_valid x h

def lpqOrder10Cert2000 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4889,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 4, 4, 2, 2, 0, 5, 3, 3, 1, 1, 1, 1, 3, 3, 5, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 3, 6, 1, 6, 7, 7, 9, 1, 1, 1, 3, 6, 6, 2, 7, 7, 9, 2, 2, 2, 3, 7, 7, 7, 3, 7, 9, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 7, 7, 7, 9, 9, 5, 0, 3, 3, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 3, 7, 7, 7, 7, 7, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 7, 7, 7, 9, 9, 9, 0, 3, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2000_valid : lpqSparseCertificateCheck lpqOrder10Cert2000 = true := by
  decide +kernel

theorem lpqOrder10Cert2000_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2000 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2000_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2000.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2000 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2000 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2000 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2000 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2000 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2000 lpqOrder10Cert2000_semantic_valid) s

theorem lpqOrder10Cert2000_real_primal_bound (x : Fin lpqOrder10Cert2000.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2000 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2000 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2000 lpqOrder10Cert2000_valid x h

def lpqOrder10Cert2001 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4890,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 3, 6, 1, 6, 7, 7, 8, 1, 1, 1, 3, 6, 6, 2, 7, 7, 8, 2, 2, 2, 3, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 3, 7, 7, 7, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 8, 7, 8, 0, 0, 8, 3, 7, 7, 7, 9, 9, 9, 0, 3, 3, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2001_valid : lpqSparseCertificateCheck lpqOrder10Cert2001 = true := by
  decide +kernel

theorem lpqOrder10Cert2001_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2001 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2001_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2001.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2001 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2001 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2001 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2001 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2001 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2001 lpqOrder10Cert2001_semantic_valid) s

theorem lpqOrder10Cert2001_real_primal_bound (x : Fin lpqOrder10Cert2001.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2001 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2001 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2001 lpqOrder10Cert2001_valid x h

def lpqOrder10Cert2002 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4891,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 3, 3, 3, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 9, 0, 3, 0, 0, 6, 1, 6, 8, 8, 9, 1, 3, 1, 1, 6, 6, 2, 8, 8, 9, 2, 3, 2, 0, 8, 8, 8, 3, 7, 7, 0, 3, 3, 3, 8, 8, 8, 7, 4, 7, 0, 4, 4, 4, 9, 9, 8, 7, 7, 5, 0, 5, 3, 5, 6, 6, 6, 8, 8, 9, 6, 3, 0, 0, 8, 8, 8, 7, 7, 7, 0, 7, 3, 3, 8, 8, 8, 8, 8, 9, 0, 3, 8, 0, 9, 9, 6, 9, 9, 9, 0, 3, 0, 9],
  demands := [(2, 5), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2002_valid : lpqSparseCertificateCheck lpqOrder10Cert2002 = true := by
  decide +kernel

theorem lpqOrder10Cert2002_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2002 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2002_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2002.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2002 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2002 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2002 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2002 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2002 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2002 lpqOrder10Cert2002_semantic_valid) s

theorem lpqOrder10Cert2002_real_primal_bound (x : Fin lpqOrder10Cert2002.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2002 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2002 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2002 lpqOrder10Cert2002_valid x h

def lpqOrder10Cert2003 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4892,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 4, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 3, 6, 1, 6, 7, 7, 8, 1, 1, 1, 3, 6, 6, 2, 7, 7, 8, 2, 2, 2, 3, 7, 7, 7, 3, 7, 8, 0, 3, 3, 3, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 3, 7, 7, 7, 7, 7, 8, 0, 7, 0, 3, 8, 8, 8, 8, 8, 8, 0, 0, 8, 3, 7, 7, 7, 9, 9, 9, 0, 3, 3, 9],
  demands := [(6, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2003_valid : lpqSparseCertificateCheck lpqOrder10Cert2003 = true := by
  decide +kernel

theorem lpqOrder10Cert2003_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2003 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2003_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2003.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2003 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2003 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2003 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2003 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2003 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2003 lpqOrder10Cert2003_semantic_valid) s

theorem lpqOrder10Cert2003_real_primal_bound (x : Fin lpqOrder10Cert2003.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2003 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2003 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2003 lpqOrder10Cert2003_valid x h

def lpqOrder10Cert2004 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4893,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 3, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 0, 4, 2, 2, 3, 3, 3, 1, 1, 1, 4, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 3, 0, 0, 6, 1, 6, 8, 8, 8, 1, 3, 1, 1, 6, 6, 2, 8, 8, 8, 2, 3, 2, 2, 8, 8, 8, 3, 7, 7, 0, 3, 3, 3, 8, 8, 8, 7, 4, 7, 0, 4, 4, 4, 8, 8, 8, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 8, 8, 8, 6, 3, 0, 0, 8, 8, 8, 7, 7, 7, 0, 7, 3, 3, 8, 8, 8, 8, 8, 8, 0, 3, 8, 0, 9, 9, 9, 9, 9, 9, 0, 3, 0, 9],
  demands := [(6, 7)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2004_valid : lpqSparseCertificateCheck lpqOrder10Cert2004 = true := by
  decide +kernel

theorem lpqOrder10Cert2004_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2004 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2004_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2004.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2004 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2004 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2004 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2004 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2004 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2004 lpqOrder10Cert2004_semantic_valid) s

theorem lpqOrder10Cert2004_real_primal_bound (x : Fin lpqOrder10Cert2004.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2004 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2004 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2004 lpqOrder10Cert2004_valid x h

def lpqOrder10Cert2005 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4897,
  edges := [(0, 6), (0, 9), (1, 6), (1, 9), (2, 6), (2, 9), (3, 7), (3, 8), (4, 7), (4, 8), (5, 7), (5, 8), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 0, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 2, 2, 1, 2, 0, 2, 3, 3, 3, 1, 2, 2, 1, 2, 2, 0, 3, 3, 3, 1, 2, 2, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 2, 3, 3, 3, 2, 0, 2, 2, 1, 1, 2, 3, 3, 3, 2, 2, 0, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 0, 3, 1, 2, 2, 2, 2, 1, 1, 1, 3, 0, 2, 1, 2, 2, 2, 1, 1, 1, 1, 2, 0, 3, 1, 1, 1, 2, 2, 2, 2, 1, 3, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 9, 6, 0, 6, 1, 6, 8, 8, 8, 1, 9, 6, 1, 6, 6, 2, 8, 8, 8, 2, 9, 6, 2, 9, 9, 9, 3, 7, 7, 8, 3, 3, 7, 9, 9, 9, 7, 4, 7, 8, 4, 4, 7, 9, 9, 9, 7, 7, 5, 8, 5, 5, 7, 6, 6, 6, 8, 8, 8, 6, 9, 6, 0, 9, 9, 9, 7, 7, 7, 8, 7, 3, 7, 6, 6, 6, 8, 8, 8, 8, 3, 8, 7, 9, 9, 9, 7, 7, 7, 0, 9, 6, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2005_valid : lpqSparseCertificateCheck lpqOrder10Cert2005 = true := by
  decide +kernel

theorem lpqOrder10Cert2005_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2005 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2005_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2005.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2005 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2005 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2005 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2005 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2005 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2005 lpqOrder10Cert2005_semantic_valid) s

theorem lpqOrder10Cert2005_real_primal_bound (x : Fin lpqOrder10Cert2005.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2005 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2005 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2005 lpqOrder10Cert2005_valid x h

def lpqOrder10Cert2006 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4898,
  edges := [(0, 6), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 6, 6, 8, 8, 8, 0, 0, 6, 6, 6, 1, 6, 8, 8, 8, 1, 1, 6, 6, 6, 6, 2, 8, 8, 8, 2, 2, 6, 6, 6, 6, 6, 3, 8, 8, 8, 8, 3, 3, 6, 6, 6, 8, 4, 8, 8, 8, 4, 4, 6, 6, 6, 8, 8, 5, 8, 8, 5, 5, 6, 6, 6, 8, 8, 8, 6, 0, 6, 6, 7, 7, 7, 8, 8, 8, 0, 7, 7, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 3, 6, 6, 6, 9, 9, 9, 9, 8, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2006_valid : lpqSparseCertificateCheck lpqOrder10Cert2006 = true := by
  decide +kernel

theorem lpqOrder10Cert2006_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2006 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2006_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2006.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2006 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2006 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2006 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2006 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2006 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2006 lpqOrder10Cert2006_semantic_valid) s

theorem lpqOrder10Cert2006_real_primal_bound (x : Fin lpqOrder10Cert2006.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2006 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2006 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2006 lpqOrder10Cert2006_valid x h

def lpqOrder10Cert2007 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4899,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 9, 0, 0, 0, 0, 6, 1, 6, 7, 8, 9, 1, 1, 1, 0, 6, 6, 2, 7, 8, 9, 2, 2, 2, 0, 7, 7, 7, 3, 8, 9, 0, 3, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 8, 9, 6, 0, 0, 0, 7, 7, 7, 7, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2007_valid : lpqSparseCertificateCheck lpqOrder10Cert2007 = true := by
  decide +kernel

theorem lpqOrder10Cert2007_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2007 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2007_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2007.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2007 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2007 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2007 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2007 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2007 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2007 lpqOrder10Cert2007_semantic_valid) s

theorem lpqOrder10Cert2007_real_primal_bound (x : Fin lpqOrder10Cert2007.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2007 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2007 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2007 lpqOrder10Cert2007_valid x h

def lpqOrder10Cert2008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4900,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 9, 9, 0, 3, 0, 3, 8, 8, 8, 9, 4, 8, 0, 0, 4, 4, 8, 8, 8, 9, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 7, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2008_valid : lpqSparseCertificateCheck lpqOrder10Cert2008 = true := by
  decide +kernel

theorem lpqOrder10Cert2008_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2008 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2008_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2008.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2008 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2008 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2008 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2008 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2008 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2008 lpqOrder10Cert2008_semantic_valid) s

theorem lpqOrder10Cert2008_real_primal_bound (x : Fin lpqOrder10Cert2008.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2008 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2008 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2008 lpqOrder10Cert2008_valid x h

def lpqOrder10Cert2009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4901,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 0, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 6, 8, 4, 8, 0, 0, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2009_valid : lpqSparseCertificateCheck lpqOrder10Cert2009 = true := by
  decide +kernel

theorem lpqOrder10Cert2009_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2009 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2009_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2009.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2009 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2009 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2009 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2009 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2009 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2009 lpqOrder10Cert2009_semantic_valid) s

theorem lpqOrder10Cert2009_real_primal_bound (x : Fin lpqOrder10Cert2009.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2009 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2009 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2009 lpqOrder10Cert2009_valid x h

def lpqOrder10Cert2010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4902,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 2, 6, 1, 6, 7, 8, 8, 1, 1, 1, 2, 6, 6, 2, 7, 9, 9, 2, 2, 0, 2, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 2, 7, 7, 7, 7, 8, 8, 0, 7, 0, 2, 8, 8, 6, 8, 8, 8, 0, 0, 8, 3, 6, 6, 9, 9, 9, 9, 2, 2, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2010_valid : lpqSparseCertificateCheck lpqOrder10Cert2010 = true := by
  decide +kernel

theorem lpqOrder10Cert2010_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2010 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2010_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2010.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2010 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2010 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2010 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2010 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2010 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2010 lpqOrder10Cert2010_semantic_valid) s

theorem lpqOrder10Cert2010_real_primal_bound (x : Fin lpqOrder10Cert2010.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2010 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2010 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2010 lpqOrder10Cert2010_valid x h

def lpqOrder10Cert2011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4903,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 8, 8, 0, 0, 0, 0, 6, 1, 6, 7, 8, 8, 1, 1, 1, 0, 6, 6, 2, 7, 8, 8, 2, 2, 2, 0, 7, 7, 7, 3, 8, 8, 0, 3, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 7, 8, 8, 6, 0, 0, 0, 7, 7, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2011_valid : lpqSparseCertificateCheck lpqOrder10Cert2011 = true := by
  decide +kernel

theorem lpqOrder10Cert2011_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2011 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2011_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2011.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2011 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2011 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2011 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2011 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2011 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2011 lpqOrder10Cert2011_semantic_valid) s

theorem lpqOrder10Cert2011_real_primal_bound (x : Fin lpqOrder10Cert2011.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2011 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2011 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2011 lpqOrder10Cert2011_valid x h

def lpqOrder10Cert2012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4905,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 4, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 1, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 8, 9, 2, 0, 2, 1, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 6, 9, 6, 9, 9, 5, 1, 1, 3, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 1, 7, 7, 6, 7, 7, 9, 0, 7, 0, 1, 8, 6, 8, 8, 8, 9, 0, 0, 8, 3, 6, 9, 6, 9, 9, 9, 1, 1, 3, 9],
  demands := [(0, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2012_valid : lpqSparseCertificateCheck lpqOrder10Cert2012 = true := by
  decide +kernel

theorem lpqOrder10Cert2012_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2012 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2012_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2012.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2012 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2012 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2012 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2012 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2012 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2012 lpqOrder10Cert2012_semantic_valid) s

theorem lpqOrder10Cert2012_real_primal_bound (x : Fin lpqOrder10Cert2012.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2012 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2012 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2012 lpqOrder10Cert2012_valid x h

def lpqOrder10Cert2013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4906,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 9, 0, 0, 0, 0, 6, 1, 6, 7, 7, 9, 1, 1, 1, 0, 6, 6, 2, 8, 8, 9, 2, 0, 2, 0, 7, 7, 8, 3, 7, 9, 0, 3, 3, 3, 7, 7, 8, 7, 4, 9, 0, 4, 4, 4, 9, 6, 6, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 7, 7, 9, 6, 0, 0, 0, 7, 7, 6, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2013_valid : lpqSparseCertificateCheck lpqOrder10Cert2013 = true := by
  decide +kernel

theorem lpqOrder10Cert2013_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2013 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2013_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2013.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2013 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2013 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2013 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2013 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2013 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2013 lpqOrder10Cert2013_semantic_valid) s

theorem lpqOrder10Cert2013_real_primal_bound (x : Fin lpqOrder10Cert2013.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2013 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2013 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2013 lpqOrder10Cert2013_valid x h

def lpqOrder10Cert2014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4907,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 3, 1, 1, 3, 1, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 1, 6, 1, 6, 7, 7, 9, 1, 1, 0, 1, 6, 6, 2, 8, 7, 8, 2, 0, 2, 1, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 9, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 1, 7, 7, 6, 7, 7, 8, 0, 7, 0, 1, 8, 6, 8, 8, 7, 8, 0, 0, 8, 3, 6, 9, 6, 9, 9, 9, 1, 1, 3, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2014_valid : lpqSparseCertificateCheck lpqOrder10Cert2014 = true := by
  decide +kernel

theorem lpqOrder10Cert2014_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2014 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2014_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2014.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2014 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2014 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2014 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2014 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2014 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2014 lpqOrder10Cert2014_semantic_valid) s

theorem lpqOrder10Cert2014_real_primal_bound (x : Fin lpqOrder10Cert2014.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2014 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2014 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2014 lpqOrder10Cert2014_valid x h

def lpqOrder10Cert2015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 4908,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 4, 2, 1, 3, 1, 3, 2, 2, 2, 0, 2, 2, 3, 1, 1, 1, 2, 2, 4, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 7, 7, 8, 0, 0, 0, 0, 6, 1, 6, 7, 7, 8, 1, 1, 1, 0, 6, 6, 2, 8, 7, 8, 2, 0, 2, 0, 7, 7, 8, 3, 7, 8, 0, 3, 3, 3, 7, 7, 6, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 7, 7, 8, 6, 0, 0, 0, 7, 7, 6, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2015_valid : lpqSparseCertificateCheck lpqOrder10Cert2015 = true := by
  decide +kernel

theorem lpqOrder10Cert2015_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2015 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2015_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2015.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2015 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2015 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2015 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2015 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2015 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2015 lpqOrder10Cert2015_semantic_valid) s

theorem lpqOrder10Cert2015_real_primal_bound (x : Fin lpqOrder10Cert2015.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2015 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2015 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2015 lpqOrder10Cert2015_valid x h

end Erdos23
