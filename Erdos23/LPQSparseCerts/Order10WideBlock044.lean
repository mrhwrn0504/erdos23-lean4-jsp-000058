module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2112 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5027,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 0, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 9, 8, 3, 0, 3, 3, 7, 7, 7, 9, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2112_valid : lpqSparseCertificateCheck lpqOrder10Cert2112 = true := by
  decide +kernel

theorem lpqOrder10Cert2112_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2112 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2112_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2112.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2112 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2112 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2112 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2112 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2112 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2112 lpqOrder10Cert2112_semantic_valid) s

theorem lpqOrder10Cert2112_real_primal_bound (x : Fin lpqOrder10Cert2112.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2112 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2112 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2112 lpqOrder10Cert2112_valid x h

def lpqOrder10Cert2113 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5028,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 1, 3, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 4, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 1, 6, 1, 6, 6, 7, 7, 1, 1, 0, 1, 6, 6, 2, 6, 8, 9, 2, 0, 2, 2, 6, 6, 6, 3, 8, 7, 3, 0, 3, 1, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 9, 6, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 1, 7, 7, 6, 6, 7, 7, 0, 7, 0, 1, 8, 6, 8, 8, 8, 7, 0, 0, 8, 2, 6, 9, 9, 6, 9, 9, 1, 1, 2, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2113_valid : lpqSparseCertificateCheck lpqOrder10Cert2113 = true := by
  decide +kernel

theorem lpqOrder10Cert2113_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2113 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2113_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2113.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2113 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2113 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2113 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2113 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2113 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2113 lpqOrder10Cert2113_semantic_valid) s

theorem lpqOrder10Cert2113_real_primal_bound (x : Fin lpqOrder10Cert2113.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2113 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2113 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2113 lpqOrder10Cert2113_valid x h

def lpqOrder10Cert2114 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5029,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 4, 1, 1, 3, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 0, 6, 6, 2, 6, 7, 8, 2, 2, 0, 0, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 4, 8, 8, 6, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2114_valid : lpqSparseCertificateCheck lpqOrder10Cert2114 = true := by
  decide +kernel

theorem lpqOrder10Cert2114_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2114 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2114_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2114.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2114 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2114 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2114 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2114 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2114 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2114 lpqOrder10Cert2114_semantic_valid) s

theorem lpqOrder10Cert2114_real_primal_bound (x : Fin lpqOrder10Cert2114.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2114 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2114 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2114 lpqOrder10Cert2114_valid x h

def lpqOrder10Cert2115 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5030,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 2, 6, 1, 6, 6, 7, 8, 1, 1, 1, 2, 6, 6, 2, 6, 7, 9, 2, 2, 0, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 2, 7, 7, 7, 6, 7, 8, 0, 7, 0, 2, 8, 8, 6, 8, 8, 8, 0, 0, 8, 3, 6, 6, 9, 9, 9, 9, 2, 2, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2115_valid : lpqSparseCertificateCheck lpqOrder10Cert2115 = true := by
  decide +kernel

theorem lpqOrder10Cert2115_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2115 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2115_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2115.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2115 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2115 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2115 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2115 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2115 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2115 lpqOrder10Cert2115_semantic_valid) s

theorem lpqOrder10Cert2115_real_primal_bound (x : Fin lpqOrder10Cert2115.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2115 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2115 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2115 lpqOrder10Cert2115_valid x h

def lpqOrder10Cert2116 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5031,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 0, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 6, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2116_valid : lpqSparseCertificateCheck lpqOrder10Cert2116 = true := by
  decide +kernel

theorem lpqOrder10Cert2116_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2116 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2116_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2116.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2116 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2116 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2116 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2116 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2116 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2116 lpqOrder10Cert2116_semantic_valid) s

theorem lpqOrder10Cert2116_real_primal_bound (x : Fin lpqOrder10Cert2116.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2116 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2116 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2116 lpqOrder10Cert2116_valid x h

def lpqOrder10Cert2117 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5032,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 4, 1, 1, 1, 3, 2, 2, 2, 0, 2, 4, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 0, 6, 6, 6, 3, 7, 9, 3, 3, 3, 0, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 6, 6, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5), (3, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2117_valid : lpqSparseCertificateCheck lpqOrder10Cert2117 = true := by
  decide +kernel

theorem lpqOrder10Cert2117_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2117 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2117_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2117.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2117 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2117 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2117 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2117 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2117 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2117 lpqOrder10Cert2117_semantic_valid) s

theorem lpqOrder10Cert2117_real_primal_bound (x : Fin lpqOrder10Cert2117.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2117 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2117 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2117 lpqOrder10Cert2117_valid x h

def lpqOrder10Cert2118 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5033,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 7, 8, 3, 3, 3, 0, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2118_valid : lpqSparseCertificateCheck lpqOrder10Cert2118 = true := by
  decide +kernel

theorem lpqOrder10Cert2118_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2118 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2118_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2118.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2118 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2118 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2118 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2118 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2118 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2118 lpqOrder10Cert2118_semantic_valid) s

theorem lpqOrder10Cert2118_real_primal_bound (x : Fin lpqOrder10Cert2118.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2118 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2118 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2118 lpqOrder10Cert2118_valid x h

def lpqOrder10Cert2119 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5034,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 4, 1, 3, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 4, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 8, 9, 2, 0, 2, 2, 6, 6, 6, 3, 8, 7, 3, 0, 3, 0, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 9, 6, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2119_valid : lpqSparseCertificateCheck lpqOrder10Cert2119 = true := by
  decide +kernel

theorem lpqOrder10Cert2119_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2119 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2119_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2119.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2119 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2119 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2119 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2119 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2119 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2119 lpqOrder10Cert2119_semantic_valid) s

theorem lpqOrder10Cert2119_real_primal_bound (x : Fin lpqOrder10Cert2119.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2119 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2119 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2119 lpqOrder10Cert2119_valid x h

def lpqOrder10Cert2120 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5035,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 0, 6, 6, 6, 3, 7, 8, 3, 3, 3, 0, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 6, 6, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2120_valid : lpqSparseCertificateCheck lpqOrder10Cert2120 = true := by
  decide +kernel

theorem lpqOrder10Cert2120_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2120 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2120_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2120.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2120 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2120 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2120 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2120 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2120 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2120 lpqOrder10Cert2120_semantic_valid) s

theorem lpqOrder10Cert2120_real_primal_bound (x : Fin lpqOrder10Cert2120.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2120 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2120 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2120 lpqOrder10Cert2120_valid x h

def lpqOrder10Cert2121 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5036,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 2, 6, 1, 6, 6, 7, 7, 1, 1, 1, 2, 6, 6, 2, 6, 9, 9, 2, 0, 2, 2, 6, 6, 6, 3, 9, 9, 3, 0, 3, 3, 7, 7, 9, 9, 4, 7, 0, 4, 0, 4, 7, 7, 9, 9, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 2, 7, 7, 6, 6, 7, 7, 0, 7, 0, 4, 8, 8, 8, 8, 7, 7, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 4, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2121_valid : lpqSparseCertificateCheck lpqOrder10Cert2121 = true := by
  decide +kernel

theorem lpqOrder10Cert2121_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2121 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2121_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2121.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2121 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2121 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2121 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2121 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2121 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2121 lpqOrder10Cert2121_semantic_valid) s

theorem lpqOrder10Cert2121_real_primal_bound (x : Fin lpqOrder10Cert2121.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2121 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2121 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2121 lpqOrder10Cert2121_valid x h

def lpqOrder10Cert2122 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5037,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 2, 6, 1, 6, 6, 7, 7, 1, 1, 1, 2, 6, 6, 2, 6, 8, 9, 2, 0, 2, 2, 6, 6, 6, 3, 9, 9, 3, 0, 0, 3, 7, 7, 8, 9, 4, 7, 0, 4, 4, 4, 7, 7, 9, 9, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 2, 7, 7, 6, 6, 7, 7, 0, 7, 0, 4, 8, 8, 8, 6, 8, 7, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 4, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2122_valid : lpqSparseCertificateCheck lpqOrder10Cert2122 = true := by
  decide +kernel

theorem lpqOrder10Cert2122_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2122 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2122_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2122.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2122 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2122 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2122 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2122 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2122 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2122 lpqOrder10Cert2122_semantic_valid) s

theorem lpqOrder10Cert2122_real_primal_bound (x : Fin lpqOrder10Cert2122.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2122 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2122 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2122 lpqOrder10Cert2122_valid x h

def lpqOrder10Cert2123 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5038,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 2, 6, 1, 6, 6, 7, 7, 1, 1, 1, 2, 6, 6, 2, 6, 8, 9, 2, 0, 2, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 9, 9, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 2, 7, 7, 6, 6, 7, 7, 0, 7, 0, 4, 8, 8, 8, 8, 8, 7, 0, 0, 8, 2, 6, 6, 9, 9, 9, 9, 2, 4, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2123_valid : lpqSparseCertificateCheck lpqOrder10Cert2123 = true := by
  decide +kernel

theorem lpqOrder10Cert2123_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2123 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2123_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2123.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2123 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2123 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2123 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2123 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2123 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2123 lpqOrder10Cert2123_semantic_valid) s

theorem lpqOrder10Cert2123_real_primal_bound (x : Fin lpqOrder10Cert2123.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2123 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2123 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2123 lpqOrder10Cert2123_valid x h

def lpqOrder10Cert2124 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5039,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 3, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 2, 0, 6, 1, 6, 6, 7, 7, 1, 1, 2, 1, 6, 6, 2, 6, 8, 8, 2, 0, 2, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 8, 8, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 2, 0, 7, 7, 6, 6, 7, 7, 0, 7, 4, 0, 6, 6, 8, 8, 8, 8, 2, 4, 8, 2, 9, 9, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2124_valid : lpqSparseCertificateCheck lpqOrder10Cert2124 = true := by
  decide +kernel

theorem lpqOrder10Cert2124_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2124 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2124_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2124.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2124 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2124 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2124 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2124 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2124 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2124 lpqOrder10Cert2124_semantic_valid) s

theorem lpqOrder10Cert2124_real_primal_bound (x : Fin lpqOrder10Cert2124.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2124 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2124 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2124 lpqOrder10Cert2124_valid x h

def lpqOrder10Cert2125 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5040,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 0, 6, 6, 2, 6, 8, 9, 2, 0, 2, 2, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 9, 9, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2125_valid : lpqSparseCertificateCheck lpqOrder10Cert2125 = true := by
  decide +kernel

theorem lpqOrder10Cert2125_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2125 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2125_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2125.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2125 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2125 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2125 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2125 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2125 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2125 lpqOrder10Cert2125_semantic_valid) s

theorem lpqOrder10Cert2125_real_primal_bound (x : Fin lpqOrder10Cert2125.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2125 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2125 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2125 lpqOrder10Cert2125_valid x h

def lpqOrder10Cert2126 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5041,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 3, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 0, 0, 6, 6, 2, 6, 8, 8, 2, 0, 2, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 8, 8, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2126_valid : lpqSparseCertificateCheck lpqOrder10Cert2126 = true := by
  decide +kernel

theorem lpqOrder10Cert2126_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2126 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2126_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2126.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2126 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2126 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2126 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2126 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2126 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2126 lpqOrder10Cert2126_semantic_valid) s

theorem lpqOrder10Cert2126_real_primal_bound (x : Fin lpqOrder10Cert2126.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2126 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2126 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2126 lpqOrder10Cert2126_valid x h

def lpqOrder10Cert2127 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5042,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 1, 6, 1, 6, 6, 7, 7, 1, 1, 0, 1, 6, 6, 2, 6, 8, 8, 2, 0, 2, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 8, 8, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 1, 7, 7, 6, 6, 7, 7, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2127_valid : lpqSparseCertificateCheck lpqOrder10Cert2127 = true := by
  decide +kernel

theorem lpqOrder10Cert2127_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2127 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2127_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2127.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2127 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2127 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2127 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2127 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2127 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2127 lpqOrder10Cert2127_semantic_valid) s

theorem lpqOrder10Cert2127_real_primal_bound (x : Fin lpqOrder10Cert2127.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2127 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2127 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2127 lpqOrder10Cert2127_valid x h

def lpqOrder10Cert2128 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5043,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 0, 1, 6, 6, 2, 6, 8, 8, 2, 0, 2, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 8, 8, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2128_valid : lpqSparseCertificateCheck lpqOrder10Cert2128 = true := by
  decide +kernel

theorem lpqOrder10Cert2128_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2128 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2128_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2128.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2128 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2128 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2128 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2128 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2128 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2128 lpqOrder10Cert2128_semantic_valid) s

theorem lpqOrder10Cert2128_real_primal_bound (x : Fin lpqOrder10Cert2128.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2128 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2128 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2128 lpqOrder10Cert2128_valid x h

def lpqOrder10Cert2129 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5044,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 3, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 8, 8, 2, 0, 2, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 8, 8, 4, 7, 0, 4, 4, 4, 7, 7, 8, 8, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 6, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2129_valid : lpqSparseCertificateCheck lpqOrder10Cert2129 = true := by
  decide +kernel

theorem lpqOrder10Cert2129_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2129 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2129_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2129.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2129 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2129 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2129 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2129 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2129 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2129 lpqOrder10Cert2129_semantic_valid) s

theorem lpqOrder10Cert2129_real_primal_bound (x : Fin lpqOrder10Cert2129.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2129 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2129 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2129 lpqOrder10Cert2129_valid x h

def lpqOrder10Cert2130 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5045,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 4, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 9, 0, 0, 0, 0, 6, 1, 6, 6, 7, 9, 1, 1, 1, 1, 6, 6, 2, 6, 7, 9, 2, 2, 2, 2, 6, 6, 6, 3, 7, 9, 3, 3, 3, 0, 7, 7, 7, 7, 4, 9, 0, 4, 4, 4, 9, 9, 9, 6, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 7, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2130_valid : lpqSparseCertificateCheck lpqOrder10Cert2130 = true := by
  decide +kernel

theorem lpqOrder10Cert2130_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2130 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2130_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2130.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2130 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2130 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2130 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2130 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2130 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2130 lpqOrder10Cert2130_semantic_valid) s

theorem lpqOrder10Cert2130_real_primal_bound (x : Fin lpqOrder10Cert2130.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2130 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2130 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2130 lpqOrder10Cert2130_valid x h

def lpqOrder10Cert2131 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5046,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 7, 8, 3, 3, 3, 0, 7, 7, 7, 7, 4, 9, 0, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 7, 8, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2131_valid : lpqSparseCertificateCheck lpqOrder10Cert2131 = true := by
  decide +kernel

theorem lpqOrder10Cert2131_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2131 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2131_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2131.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2131 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2131 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2131 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2131 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2131 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2131 lpqOrder10Cert2131_semantic_valid) s

theorem lpqOrder10Cert2131_real_primal_bound (x : Fin lpqOrder10Cert2131.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2131 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2131 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2131 lpqOrder10Cert2131_valid x h

def lpqOrder10Cert2132 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5047,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 8, 0, 0, 0, 0, 6, 1, 6, 6, 7, 8, 1, 1, 1, 1, 6, 6, 2, 6, 7, 8, 2, 2, 2, 2, 6, 6, 6, 3, 7, 8, 3, 3, 3, 0, 7, 7, 7, 7, 4, 8, 0, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 7, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2132_valid : lpqSparseCertificateCheck lpqOrder10Cert2132 = true := by
  decide +kernel

theorem lpqOrder10Cert2132_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2132 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2132_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2132.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2132 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2132 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2132 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2132 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2132 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2132 lpqOrder10Cert2132_semantic_valid) s

theorem lpqOrder10Cert2132_real_primal_bound (x : Fin lpqOrder10Cert2132.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2132 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2132 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2132 lpqOrder10Cert2132_valid x h

def lpqOrder10Cert2133 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5048,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 4, 1, 3, 1, 3, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 4, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 2, 2, 2, 6, 6, 6, 3, 8, 7, 3, 0, 3, 0, 7, 7, 7, 8, 4, 7, 0, 4, 4, 4, 7, 7, 7, 6, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2133_valid : lpqSparseCertificateCheck lpqOrder10Cert2133 = true := by
  decide +kernel

theorem lpqOrder10Cert2133_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2133 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2133_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2133.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2133 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2133 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2133 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2133 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2133 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2133 lpqOrder10Cert2133_semantic_valid) s

theorem lpqOrder10Cert2133_real_primal_bound (x : Fin lpqOrder10Cert2133.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2133 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2133 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2133 lpqOrder10Cert2133_valid x h

def lpqOrder10Cert2134 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5049,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 4, 4, 1, 3, 3, 3, 2, 2, 2, 4, 0, 2, 3, 1, 1, 1, 2, 2, 2, 4, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 2, 2, 2, 6, 6, 6, 3, 7, 7, 3, 0, 0, 0, 7, 7, 7, 6, 4, 7, 0, 4, 4, 4, 7, 7, 7, 6, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2134_valid : lpqSparseCertificateCheck lpqOrder10Cert2134 = true := by
  decide +kernel

theorem lpqOrder10Cert2134_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2134 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2134_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2134.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2134 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2134 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2134 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2134 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2134 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2134 lpqOrder10Cert2134_semantic_valid) s

theorem lpqOrder10Cert2134_real_primal_bound (x : Fin lpqOrder10Cert2134.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2134 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2134 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2134 lpqOrder10Cert2134_valid x h

def lpqOrder10Cert2135 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5050,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 2, 2, 0, 6, 6, 6, 3, 9, 9, 3, 0, 0, 3, 7, 7, 7, 9, 4, 7, 0, 4, 4, 4, 7, 7, 7, 9, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2135_valid : lpqSparseCertificateCheck lpqOrder10Cert2135 = true := by
  decide +kernel

theorem lpqOrder10Cert2135_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2135 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2135_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2135.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2135 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2135 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2135 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2135 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2135 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2135 lpqOrder10Cert2135_semantic_valid) s

theorem lpqOrder10Cert2135_real_primal_bound (x : Fin lpqOrder10Cert2135.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2135 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2135 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2135 lpqOrder10Cert2135_valid x h

def lpqOrder10Cert2136 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5051,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 2, 2, 2, 6, 6, 6, 3, 9, 9, 3, 0, 0, 3, 7, 7, 7, 9, 4, 7, 0, 4, 4, 4, 7, 7, 7, 9, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2136_valid : lpqSparseCertificateCheck lpqOrder10Cert2136 = true := by
  decide +kernel

theorem lpqOrder10Cert2136_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2136 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2136_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2136.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2136 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2136 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2136 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2136 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2136 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2136 lpqOrder10Cert2136_semantic_valid) s

theorem lpqOrder10Cert2136_real_primal_bound (x : Fin lpqOrder10Cert2136.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2136 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2136 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2136 lpqOrder10Cert2136_valid x h

def lpqOrder10Cert2137 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5052,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 3, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 2, 2, 0, 6, 6, 6, 3, 8, 9, 3, 0, 3, 3, 7, 7, 7, 8, 4, 7, 0, 4, 4, 4, 7, 7, 7, 9, 7, 5, 0, 5, 0, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 7, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2137_valid : lpqSparseCertificateCheck lpqOrder10Cert2137 = true := by
  decide +kernel

theorem lpqOrder10Cert2137_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2137 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2137_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2137.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2137 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2137 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2137 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2137 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2137 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2137 lpqOrder10Cert2137_semantic_valid) s

theorem lpqOrder10Cert2137_real_primal_bound (x : Fin lpqOrder10Cert2137.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2137 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2137 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2137 lpqOrder10Cert2137_valid x h

def lpqOrder10Cert2138 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5053,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 0, 6, 6, 2, 6, 7, 7, 2, 2, 0, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 7, 0, 4, 4, 4, 7, 7, 7, 8, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 6, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2138_valid : lpqSparseCertificateCheck lpqOrder10Cert2138 = true := by
  decide +kernel

theorem lpqOrder10Cert2138_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2138 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2138_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2138.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2138 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2138 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2138 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2138 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2138 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2138 lpqOrder10Cert2138_semantic_valid) s

theorem lpqOrder10Cert2138_real_primal_bound (x : Fin lpqOrder10Cert2138.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2138 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2138 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2138 lpqOrder10Cert2138_valid x h

def lpqOrder10Cert2139 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5054,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 2, 0, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 7, 0, 4, 4, 4, 7, 7, 7, 8, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 6, 7, 7, 0, 7, 0, 0, 8, 8, 6, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2139_valid : lpqSparseCertificateCheck lpqOrder10Cert2139 = true := by
  decide +kernel

theorem lpqOrder10Cert2139_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2139 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2139_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2139.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2139 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2139 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2139 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2139 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2139 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2139 lpqOrder10Cert2139_semantic_valid) s

theorem lpqOrder10Cert2139_real_primal_bound (x : Fin lpqOrder10Cert2139.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2139 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2139 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2139 lpqOrder10Cert2139_valid x h

def lpqOrder10Cert2140 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5055,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 2, 2, 2, 6, 6, 6, 3, 8, 8, 3, 0, 3, 3, 7, 7, 7, 8, 4, 7, 0, 4, 4, 4, 7, 7, 7, 8, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 6, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2140_valid : lpqSparseCertificateCheck lpqOrder10Cert2140 = true := by
  decide +kernel

theorem lpqOrder10Cert2140_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2140 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2140_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2140.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2140 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2140 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2140 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2140 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2140 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2140 lpqOrder10Cert2140_semantic_valid) s

theorem lpqOrder10Cert2140_real_primal_bound (x : Fin lpqOrder10Cert2140.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2140 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2140 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2140 lpqOrder10Cert2140_valid x h

def lpqOrder10Cert2141 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5056,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 3, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 7, 7, 0, 0, 0, 0, 6, 1, 6, 6, 7, 7, 1, 1, 1, 1, 6, 6, 2, 6, 7, 7, 2, 2, 2, 2, 6, 6, 6, 3, 7, 7, 3, 3, 3, 3, 7, 7, 7, 7, 4, 7, 0, 4, 4, 4, 7, 7, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 7, 7, 6, 0, 0, 0, 7, 7, 7, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2141_valid : lpqSparseCertificateCheck lpqOrder10Cert2141 = true := by
  decide +kernel

theorem lpqOrder10Cert2141_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2141 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2141_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2141.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2141 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2141 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2141 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2141 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2141 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2141 lpqOrder10Cert2141_semantic_valid) s

theorem lpqOrder10Cert2141_real_primal_bound (x : Fin lpqOrder10Cert2141.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2141 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2141 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2141 lpqOrder10Cert2141_valid x h

def lpqOrder10Cert2142 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5058,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 4, 1, 1, 1, 3, 2, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 9, 0, 0, 0, 0, 6, 1, 6, 6, 6, 9, 1, 1, 1, 1, 6, 6, 2, 6, 6, 9, 2, 2, 2, 2, 6, 6, 6, 3, 6, 9, 3, 3, 3, 3, 6, 6, 6, 6, 4, 9, 4, 4, 4, 0, 9, 9, 9, 9, 6, 5, 0, 0, 0, 5, 6, 6, 6, 6, 6, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 6, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2142_valid : lpqSparseCertificateCheck lpqOrder10Cert2142 = true := by
  decide +kernel

theorem lpqOrder10Cert2142_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2142 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2142_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2142.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2142 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2142 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2142 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2142 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2142 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2142 lpqOrder10Cert2142_semantic_valid) s

theorem lpqOrder10Cert2142_real_primal_bound (x : Fin lpqOrder10Cert2142.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2142 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2142 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2142 lpqOrder10Cert2142_valid x h

def lpqOrder10Cert2143 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5059,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 9, 0, 0, 0, 0, 6, 1, 6, 6, 6, 9, 1, 1, 1, 1, 6, 6, 2, 6, 6, 9, 2, 2, 2, 2, 6, 6, 6, 3, 6, 9, 3, 3, 3, 3, 6, 6, 6, 6, 4, 9, 4, 4, 4, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 6, 6, 6, 9, 6, 0, 0, 0, 7, 7, 7, 7, 7, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2143_valid : lpqSparseCertificateCheck lpqOrder10Cert2143 = true := by
  decide +kernel

theorem lpqOrder10Cert2143_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2143 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2143_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2143.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2143 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2143 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2143 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2143 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2143 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2143 lpqOrder10Cert2143_semantic_valid) s

theorem lpqOrder10Cert2143_real_primal_bound (x : Fin lpqOrder10Cert2143.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2143 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2143 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2143 lpqOrder10Cert2143_valid x h

def lpqOrder10Cert2144 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5060,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 4, 1, 1, 3, 3, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 8, 0, 0, 0, 0, 6, 1, 6, 6, 6, 8, 1, 1, 1, 1, 6, 6, 2, 6, 6, 8, 2, 2, 2, 2, 6, 6, 6, 3, 6, 8, 3, 3, 3, 3, 6, 6, 6, 6, 4, 8, 4, 4, 0, 0, 8, 8, 8, 8, 6, 5, 0, 0, 5, 5, 6, 6, 6, 6, 6, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 6, 8, 0, 0, 8, 0, 9, 9, 9, 9, 6, 9, 0, 0, 0, 9],
  demands := [(4, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2144_valid : lpqSparseCertificateCheck lpqOrder10Cert2144 = true := by
  decide +kernel

theorem lpqOrder10Cert2144_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2144 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2144_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2144.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2144 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2144 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2144 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2144 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2144 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2144 lpqOrder10Cert2144_semantic_valid) s

theorem lpqOrder10Cert2144_real_primal_bound (x : Fin lpqOrder10Cert2144.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2144 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2144 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2144 lpqOrder10Cert2144_valid x h

def lpqOrder10Cert2145 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5061,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 8, 0, 0, 0, 0, 6, 1, 6, 6, 6, 8, 1, 1, 1, 1, 6, 6, 2, 6, 6, 8, 2, 2, 2, 2, 6, 6, 6, 3, 6, 8, 3, 3, 3, 3, 6, 6, 6, 6, 4, 9, 4, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 6, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 6, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2145_valid : lpqSparseCertificateCheck lpqOrder10Cert2145 = true := by
  decide +kernel

theorem lpqOrder10Cert2145_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2145 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2145_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2145.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2145 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2145 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2145 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2145 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2145 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2145 lpqOrder10Cert2145_semantic_valid) s

theorem lpqOrder10Cert2145_real_primal_bound (x : Fin lpqOrder10Cert2145.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2145 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2145 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2145 lpqOrder10Cert2145_valid x h

def lpqOrder10Cert2146 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5062,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 8, 0, 0, 0, 0, 6, 1, 6, 6, 6, 8, 1, 1, 1, 1, 6, 6, 2, 6, 6, 8, 2, 2, 2, 2, 6, 6, 6, 3, 6, 8, 3, 3, 3, 3, 6, 6, 6, 6, 4, 8, 4, 4, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 6, 6, 6, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2146_valid : lpqSparseCertificateCheck lpqOrder10Cert2146 = true := by
  decide +kernel

theorem lpqOrder10Cert2146_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2146 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2146_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2146.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2146 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2146 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2146 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2146 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2146 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2146 lpqOrder10Cert2146_semantic_valid) s

theorem lpqOrder10Cert2146_real_primal_bound (x : Fin lpqOrder10Cert2146.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2146 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2146 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2146 lpqOrder10Cert2146_valid x h

def lpqOrder10Cert2147 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5063,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (4, 6), (4, 7), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 3, 2, 2, 2, 2, 0, 2, 1, 1, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 1, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 8, 0, 0, 0, 0, 6, 1, 6, 6, 6, 8, 1, 1, 1, 1, 6, 6, 2, 6, 6, 8, 2, 2, 2, 2, 6, 6, 6, 3, 6, 8, 3, 3, 3, 0, 6, 6, 6, 6, 4, 9, 4, 4, 0, 4, 8, 8, 8, 8, 9, 5, 0, 0, 5, 5, 6, 6, 6, 6, 6, 8, 6, 0, 0, 0, 7, 7, 7, 7, 7, 8, 0, 7, 0, 0, 8, 8, 8, 8, 6, 8, 0, 0, 8, 0, 9, 9, 9, 6, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2147_valid : lpqSparseCertificateCheck lpqOrder10Cert2147 = true := by
  decide +kernel

theorem lpqOrder10Cert2147_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2147 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2147_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2147.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2147 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2147 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2147 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2147 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2147 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2147 lpqOrder10Cert2147_semantic_valid) s

theorem lpqOrder10Cert2147_real_primal_bound (x : Fin lpqOrder10Cert2147.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2147 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2147 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2147 lpqOrder10Cert2147_valid x h

def lpqOrder10Cert2148 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5064,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 3, 2, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 7, 0, 0, 0, 0, 6, 1, 6, 6, 6, 7, 1, 1, 1, 1, 6, 6, 2, 6, 6, 7, 2, 2, 2, 0, 6, 6, 6, 3, 6, 7, 3, 3, 0, 3, 6, 6, 6, 6, 4, 8, 4, 0, 4, 4, 7, 7, 7, 7, 8, 5, 0, 5, 5, 5, 6, 6, 6, 6, 6, 7, 6, 0, 0, 0, 7, 7, 7, 7, 6, 7, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 6, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2148_valid : lpqSparseCertificateCheck lpqOrder10Cert2148 = true := by
  decide +kernel

theorem lpqOrder10Cert2148_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2148 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2148_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2148.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2148 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2148 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2148 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2148 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2148 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2148 lpqOrder10Cert2148_semantic_valid) s

theorem lpqOrder10Cert2148_real_primal_bound (x : Fin lpqOrder10Cert2148.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2148 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2148 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2148 lpqOrder10Cert2148_valid x h

def lpqOrder10Cert2149 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5065,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 9), (4, 6), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 3, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 1, 3, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 7, 0, 0, 0, 0, 6, 1, 6, 6, 6, 7, 1, 1, 1, 1, 6, 6, 2, 6, 6, 7, 2, 2, 2, 2, 6, 6, 6, 3, 6, 7, 3, 3, 0, 3, 6, 6, 6, 6, 4, 8, 4, 0, 4, 4, 7, 7, 7, 7, 8, 5, 0, 5, 5, 5, 6, 6, 6, 6, 6, 7, 6, 0, 0, 0, 7, 7, 7, 7, 6, 7, 0, 7, 0, 0, 8, 8, 8, 6, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2149_valid : lpqSparseCertificateCheck lpqOrder10Cert2149 = true := by
  decide +kernel

theorem lpqOrder10Cert2149_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2149 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2149_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2149.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2149 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2149 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2149 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2149 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2149 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2149 lpqOrder10Cert2149_semantic_valid) s

theorem lpqOrder10Cert2149_real_primal_bound (x : Fin lpqOrder10Cert2149.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2149 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2149 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2149 lpqOrder10Cert2149_valid x h

def lpqOrder10Cert2150 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5066,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 3, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 7, 0, 0, 0, 0, 6, 1, 6, 6, 6, 7, 1, 1, 1, 1, 6, 6, 2, 6, 6, 7, 2, 2, 2, 2, 6, 6, 6, 3, 6, 7, 3, 3, 3, 3, 6, 6, 6, 6, 4, 8, 4, 0, 4, 4, 7, 7, 7, 7, 8, 5, 0, 5, 5, 5, 6, 6, 6, 6, 6, 7, 6, 0, 0, 0, 7, 7, 7, 7, 6, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2150_valid : lpqSparseCertificateCheck lpqOrder10Cert2150 = true := by
  decide +kernel

theorem lpqOrder10Cert2150_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2150 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2150_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2150.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2150 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2150 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2150 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2150 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2150 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2150 lpqOrder10Cert2150_semantic_valid) s

theorem lpqOrder10Cert2150_real_primal_bound (x : Fin lpqOrder10Cert2150.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2150 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2150 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2150 lpqOrder10Cert2150_valid x h

def lpqOrder10Cert2151 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5067,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 3, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 7, 0, 0, 0, 0, 6, 1, 6, 6, 6, 7, 1, 1, 1, 1, 6, 6, 2, 6, 6, 7, 2, 2, 2, 2, 6, 6, 6, 3, 6, 7, 3, 3, 3, 3, 6, 6, 6, 6, 4, 7, 4, 4, 4, 4, 7, 7, 7, 7, 7, 5, 0, 5, 5, 5, 6, 6, 6, 6, 6, 7, 6, 0, 0, 0, 7, 7, 7, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2151_valid : lpqSparseCertificateCheck lpqOrder10Cert2151 = true := by
  decide +kernel

theorem lpqOrder10Cert2151_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2151 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2151_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2151.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2151 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2151 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2151 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2151 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2151 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2151 lpqOrder10Cert2151_semantic_valid) s

theorem lpqOrder10Cert2151_real_primal_bound (x : Fin lpqOrder10Cert2151.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2151 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2151 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2151 lpqOrder10Cert2151_valid x h

def lpqOrder10Cert2152 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5068,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 6), (3, 7), (3, 8), (3, 9), (4, 6), (4, 7), (4, 8), (4, 9), (5, 6), (5, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 0, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 2, 1, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 6, 6, 6, 6, 0, 0, 0, 0, 6, 1, 6, 6, 6, 6, 1, 1, 1, 1, 6, 6, 2, 6, 6, 6, 2, 2, 2, 2, 6, 6, 6, 3, 6, 6, 3, 3, 3, 3, 6, 6, 6, 6, 4, 6, 4, 4, 4, 4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 0, 0, 0, 7, 7, 7, 7, 7, 7, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2152_valid : lpqSparseCertificateCheck lpqOrder10Cert2152 = true := by
  decide +kernel

theorem lpqOrder10Cert2152_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2152 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2152_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2152.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2152 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2152 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2152 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2152 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2152 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2152 lpqOrder10Cert2152_semantic_valid) s

theorem lpqOrder10Cert2152_real_primal_bound (x : Fin lpqOrder10Cert2152.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2152 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2152 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2152 lpqOrder10Cert2152_valid x h

def lpqOrder10Cert2153 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5071,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 4, 3, 3, 4, 1, 3, 2, 3, 2, 4, 0, 3, 3, 4, 3, 1, 2, 3, 3, 3, 3, 0, 2, 5, 2, 2, 1, 4, 3, 3, 3, 2, 0, 5, 2, 2, 1, 4, 2, 4, 4, 5, 5, 0, 3, 3, 4, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 3, 1, 2, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 1, 4, 1, 1, 0, 3, 1, 3, 3, 4, 4, 1, 2, 2, 3, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 0, 6, 1, 7, 8, 8, 9, 1, 0, 6, 0, 7, 6, 2, 8, 8, 9, 0, 2, 7, 0, 6, 6, 7, 3, 8, 9, 8, 8, 3, 0, 6, 6, 7, 8, 4, 9, 8, 8, 4, 0, 9, 6, 7, 8, 8, 5, 0, 0, 6, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 0, 7, 6, 7, 8, 8, 9, 0, 7, 7, 0, 6, 6, 7, 8, 8, 9, 8, 8, 8, 0, 9, 6, 7, 8, 8, 9, 0, 0, 6, 9],
  demands := [(1, 2), (1, 5), (2, 5), (3, 9), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2153_valid : lpqSparseCertificateCheck lpqOrder10Cert2153 = true := by
  decide +kernel

theorem lpqOrder10Cert2153_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2153 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2153_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2153.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2153 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2153 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2153 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2153 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2153 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2153 lpqOrder10Cert2153_semantic_valid) s

theorem lpqOrder10Cert2153_real_primal_bound (x : Fin lpqOrder10Cert2153.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2153 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2153 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2153 lpqOrder10Cert2153_valid x h

def lpqOrder10Cert2154 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5072,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 4, 3, 3, 4, 1, 3, 2, 3, 2, 4, 0, 3, 3, 4, 3, 1, 2, 3, 3, 3, 3, 0, 2, 3, 2, 2, 1, 2, 3, 3, 3, 2, 0, 3, 2, 2, 1, 2, 2, 4, 4, 3, 3, 0, 3, 3, 2, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 3, 1, 2, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 0, 1, 1, 3, 3, 2, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 0, 6, 1, 7, 8, 8, 9, 1, 0, 6, 0, 7, 6, 2, 8, 8, 9, 0, 2, 7, 0, 6, 6, 7, 3, 8, 9, 8, 8, 3, 8, 6, 6, 7, 8, 4, 9, 8, 8, 4, 8, 9, 6, 7, 8, 8, 5, 0, 0, 9, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 0, 7, 6, 7, 8, 8, 9, 0, 7, 7, 0, 6, 6, 7, 8, 8, 9, 8, 8, 8, 8, 9, 6, 7, 8, 8, 9, 0, 0, 9, 9],
  demands := [(1, 2), (1, 5), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (16, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2154_valid : lpqSparseCertificateCheck lpqOrder10Cert2154 = true := by
  decide +kernel

theorem lpqOrder10Cert2154_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2154 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2154_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2154.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2154 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2154 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2154 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2154 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2154 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2154 lpqOrder10Cert2154_semantic_valid) s

theorem lpqOrder10Cert2154_real_primal_bound (x : Fin lpqOrder10Cert2154.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2154 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2154 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2154 lpqOrder10Cert2154_valid x h

def lpqOrder10Cert2155 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5078,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 6, 3, 3, 1, 5, 4, 2, 2, 2, 0, 6, 3, 3, 1, 5, 2, 4, 4, 6, 6, 0, 3, 3, 5, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 5, 2, 2, 0, 4, 1, 3, 3, 5, 5, 1, 2, 2, 4, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 6, 8, 8, 3, 8, 9, 1, 2, 3, 0, 6, 8, 8, 8, 4, 9, 1, 2, 4, 0, 9, 6, 7, 8, 8, 5, 0, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 0, 7, 6, 7, 8, 8, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 0, 9, 6, 7, 8, 8, 9, 0, 0, 1, 9],
  demands := [(0, 3), (0, 4), (1, 5), (2, 5), (3, 5), (4, 5), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 25],
  dualCuts := [(143, ((25 : ℚ) / (1 : ℚ))), (272, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2155_valid : lpqSparseCertificateCheck lpqOrder10Cert2155 = true := by
  decide +kernel

theorem lpqOrder10Cert2155_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2155 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2155_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2155.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2155 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2155 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2155 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2155 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2155 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2155 lpqOrder10Cert2155_semantic_valid) s

theorem lpqOrder10Cert2155_real_primal_bound (x : Fin lpqOrder10Cert2155.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2155 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2155 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2155 lpqOrder10Cert2155_valid x h

def lpqOrder10Cert2156 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5082,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 3, 4, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 8, 8, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 8, 8, 8, 0, 2, 2, 0, 9, 8, 8, 3, 8, 8, 1, 2, 3, 3, 6, 8, 8, 8, 4, 8, 1, 2, 4, 3, 6, 8, 8, 8, 8, 5, 1, 2, 5, 3, 6, 6, 7, 9, 8, 8, 6, 0, 1, 0, 7, 6, 7, 9, 8, 8, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 3, 9, 6, 7, 9, 8, 8, 0, 0, 3, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2156_valid : lpqSparseCertificateCheck lpqOrder10Cert2156 = true := by
  decide +kernel

theorem lpqOrder10Cert2156_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2156 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2156_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2156.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2156 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2156 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2156 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2156 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2156 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2156 lpqOrder10Cert2156_semantic_valid) s

theorem lpqOrder10Cert2156_real_primal_bound (x : Fin lpqOrder10Cert2156.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2156 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2156 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2156 lpqOrder10Cert2156_valid x h

def lpqOrder10Cert2157 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5083,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 0, 8, 8, 8, 8, 4, 9, 0, 0, 4, 0, 9, 6, 7, 8, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 8, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2157_valid : lpqSparseCertificateCheck lpqOrder10Cert2157 = true := by
  decide +kernel

theorem lpqOrder10Cert2157_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2157 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2157_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2157.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2157 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2157 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2157 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2157 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2157 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2157 lpqOrder10Cert2157_semantic_valid) s

theorem lpqOrder10Cert2157_real_primal_bound (x : Fin lpqOrder10Cert2157.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2157 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2157 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2157 lpqOrder10Cert2157_valid x h

def lpqOrder10Cert2158 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5086,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 3, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 0, 7, 8, 2, 8, 8, 8, 0, 2, 2, 0, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 0, 8, 8, 8, 8, 8, 5, 0, 0, 5, 0, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 7, 9, 8, 8, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2158_valid : lpqSparseCertificateCheck lpqOrder10Cert2158 = true := by
  decide +kernel

theorem lpqOrder10Cert2158_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2158 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2158_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2158.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2158 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2158 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2158 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2158 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2158 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2158 lpqOrder10Cert2158_semantic_valid) s

theorem lpqOrder10Cert2158_real_primal_bound (x : Fin lpqOrder10Cert2158.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2158 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2158 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2158 lpqOrder10Cert2158_valid x h

def lpqOrder10Cert2159 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 5094,
  edges := [(0, 5), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 3, 3, 3, 4, 0, 4, 4, 2, 3, 3, 1, 3, 3, 4, 4, 0, 4, 2, 3, 3, 3, 1, 3, 4, 4, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 2, 3, 0, 9, 1, 9, 9, 9, 0, 1, 2, 3, 1, 9, 9, 2, 9, 9, 0, 1, 2, 3, 2, 9, 9, 9, 3, 9, 0, 1, 2, 3, 3, 9, 9, 9, 9, 4, 0, 1, 2, 3, 4, 5, 9, 9, 9, 9, 5, 1, 2, 3, 0, 9, 6, 9, 9, 9, 0, 6, 2, 3, 1, 9, 9, 7, 9, 9, 0, 1, 7, 3, 2, 9, 9, 9, 8, 9, 0, 1, 2, 8, 3, 9, 9, 9, 9, 9, 0, 1, 2, 3, 9],
  demands := [(5, 6), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (32, ((25 : ℚ) / (2 : ℚ))), (64, ((25 : ℚ) / (2 : ℚ))), (128, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2159_valid : lpqSparseCertificateCheck lpqOrder10Cert2159 = true := by
  decide +kernel

theorem lpqOrder10Cert2159_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2159 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2159_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2159.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2159 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2159 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2159 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2159 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2159 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2159 lpqOrder10Cert2159_semantic_valid) s

theorem lpqOrder10Cert2159_real_primal_bound (x : Fin lpqOrder10Cert2159.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2159 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2159 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2159 lpqOrder10Cert2159_valid x h

end Erdos23
