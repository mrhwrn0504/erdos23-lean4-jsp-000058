module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert1008 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2937,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 4, 4, 2, 2, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 1, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 8, 8, 8, 9, 1, 0, 1, 3, 7, 8, 2, 8, 8, 9, 0, 2, 2, 3, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 8, 8, 8, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 6, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 8, 8, 8, 9, 9, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1008_valid : lpqSparseCertificateCheck lpqOrder10Cert1008 = true := by
  decide +kernel

theorem lpqOrder10Cert1008_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1008 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1008_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1008.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1008 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1008 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1008 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1008 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1008 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1008 lpqOrder10Cert1008_semantic_valid) s

theorem lpqOrder10Cert1008_real_primal_bound (x : Fin lpqOrder10Cert1008.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1008 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1008 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1008 lpqOrder10Cert1008_valid x h

def lpqOrder10Cert1009 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2939,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 4, 4, 4, 1, 3, 5, 3, 2, 4, 0, 4, 4, 4, 3, 1, 5, 3, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 5, 5, 1, 1, 1, 4, 4, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 3, 0, 6, 1, 7, 9, 9, 9, 1, 0, 3, 0, 7, 6, 2, 9, 9, 9, 0, 2, 3, 0, 9, 6, 7, 3, 8, 8, 0, 0, 3, 3, 9, 6, 7, 8, 4, 8, 0, 0, 4, 4, 9, 6, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 3, 0, 7, 6, 7, 9, 9, 9, 0, 7, 3, 0, 9, 6, 7, 8, 8, 8, 0, 0, 8, 3, 9, 6, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (412, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1009_valid : lpqSparseCertificateCheck lpqOrder10Cert1009 = true := by
  decide +kernel

theorem lpqOrder10Cert1009_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1009 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1009_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1009.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1009 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1009 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1009 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1009 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1009 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1009 lpqOrder10Cert1009_semantic_valid) s

theorem lpqOrder10Cert1009_real_primal_bound (x : Fin lpqOrder10Cert1009.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1009 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1009 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1009 lpqOrder10Cert1009_valid x h

def lpqOrder10Cert1010 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2940,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 5, 3, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 6, 6, 6, 3, 1, 7, 5, 4, 2, 6, 0, 2, 2, 3, 5, 1, 1, 4, 2, 6, 2, 0, 2, 3, 5, 1, 1, 4, 2, 6, 2, 2, 0, 3, 5, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 5, 5, 5, 2, 0, 6, 4, 5, 3, 7, 1, 1, 1, 4, 6, 0, 2, 3, 1, 5, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 3, 1, 6, 1, 7, 9, 9, 9, 1, 0, 3, 1, 7, 6, 2, 9, 9, 9, 0, 2, 3, 1, 6, 9, 7, 3, 8, 8, 1, 0, 3, 3, 6, 9, 7, 8, 4, 8, 1, 0, 4, 4, 6, 9, 7, 8, 8, 5, 1, 0, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 3, 1, 7, 6, 7, 9, 9, 9, 0, 7, 3, 1, 6, 9, 7, 8, 8, 8, 1, 0, 8, 3, 6, 9, 7, 9, 9, 9, 1, 0, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 49, 25],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1010_valid : lpqSparseCertificateCheck lpqOrder10Cert1010 = true := by
  decide +kernel

theorem lpqOrder10Cert1010_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1010 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1010_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1010.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1010 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1010 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1010 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1010 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1010 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1010 lpqOrder10Cert1010_semantic_valid) s

theorem lpqOrder10Cert1010_real_primal_bound (x : Fin lpqOrder10Cert1010.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1010 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1010 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1010 lpqOrder10Cert1010_valid x h

def lpqOrder10Cert1011 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2941,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 4, 4, 4, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 3, 5, 1, 1, 1, 4, 4, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 3, 0, 6, 1, 7, 9, 9, 9, 1, 0, 3, 1, 7, 6, 2, 9, 9, 9, 0, 2, 3, 0, 9, 9, 7, 3, 8, 8, 0, 0, 3, 3, 9, 9, 7, 8, 4, 8, 0, 0, 4, 4, 9, 9, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 3, 0, 7, 6, 7, 9, 9, 9, 0, 7, 3, 0, 9, 9, 7, 8, 8, 8, 0, 0, 8, 3, 9, 9, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1011_valid : lpqSparseCertificateCheck lpqOrder10Cert1011 = true := by
  decide +kernel

theorem lpqOrder10Cert1011_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1011 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1011_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1011.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1011 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1011 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1011 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1011 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1011 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1011 lpqOrder10Cert1011_semantic_valid) s

theorem lpqOrder10Cert1011_real_primal_bound (x : Fin lpqOrder10Cert1011.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1011 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1011 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1011 lpqOrder10Cert1011_valid x h

def lpqOrder10Cert1012 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2942,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 5, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 5, 3, 3, 1, 1, 1, 4, 4, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 3, 1, 6, 1, 9, 9, 9, 9, 1, 0, 3, 1, 7, 9, 2, 9, 9, 9, 0, 2, 3, 2, 6, 9, 9, 3, 8, 8, 1, 2, 3, 3, 6, 9, 9, 8, 4, 8, 1, 2, 4, 4, 6, 9, 9, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 3, 1, 7, 6, 7, 9, 9, 9, 0, 7, 3, 2, 6, 9, 9, 8, 8, 8, 1, 2, 8, 3, 6, 9, 9, 9, 9, 9, 1, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1012_valid : lpqSparseCertificateCheck lpqOrder10Cert1012 = true := by
  decide +kernel

theorem lpqOrder10Cert1012_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1012 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1012_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1012.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1012 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1012 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1012 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1012 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1012 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1012 lpqOrder10Cert1012_semantic_valid) s

theorem lpqOrder10Cert1012_real_primal_bound (x : Fin lpqOrder10Cert1012.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1012 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1012 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1012 lpqOrder10Cert1012_valid x h

def lpqOrder10Cert1013 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2943,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 3, 3, 1, 1, 1, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 3, 0, 6, 1, 9, 9, 9, 9, 1, 0, 3, 1, 7, 9, 2, 9, 9, 9, 0, 2, 3, 2, 9, 9, 9, 3, 8, 8, 0, 0, 3, 3, 9, 9, 9, 8, 4, 8, 0, 0, 4, 4, 9, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 3, 0, 7, 6, 7, 9, 9, 9, 0, 7, 3, 0, 9, 9, 9, 8, 8, 8, 0, 0, 8, 3, 9, 9, 9, 9, 9, 9, 0, 0, 3, 9],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1013_valid : lpqSparseCertificateCheck lpqOrder10Cert1013 = true := by
  decide +kernel

theorem lpqOrder10Cert1013_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1013 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1013_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1013.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1013 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1013 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1013 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1013 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1013 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1013 lpqOrder10Cert1013_semantic_valid) s

theorem lpqOrder10Cert1013_real_primal_bound (x : Fin lpqOrder10Cert1013.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1013 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1013 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1013 lpqOrder10Cert1013_valid x h

def lpqOrder10Cert1014 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2946,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 4, 2, 2, 0, 4, 3, 3, 3, 1, 3, 4, 2, 2, 4, 0, 5, 5, 5, 3, 1, 6, 4, 3, 3, 5, 0, 2, 2, 2, 4, 1, 1, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 3, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 4, 4, 2, 0, 5, 3, 4, 4, 6, 1, 1, 1, 3, 5, 0, 2, 2, 2, 4, 1, 1, 1, 1, 3, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 3, 6, 6, 1, 7, 9, 9, 9, 1, 0, 3, 6, 7, 6, 2, 9, 9, 9, 0, 2, 3, 6, 6, 6, 7, 3, 8, 8, 9, 0, 3, 3, 6, 6, 7, 8, 4, 8, 9, 0, 4, 4, 6, 6, 7, 8, 8, 5, 9, 0, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 3, 6, 7, 6, 7, 9, 9, 9, 0, 7, 3, 6, 6, 6, 7, 8, 8, 8, 9, 0, 8, 3, 6, 6, 7, 9, 9, 9, 9, 0, 3, 9],
  demands := [(0, 8), (1, 2), (1, 8), (2, 8), (2, 9), (3, 7), (4, 7), (5, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(1, ((1 : ℚ) / (2 : ℚ))), (2, ((24 : ℚ) / (1 : ℚ))), (412, ((49 : ℚ) / (2 : ℚ))), (445, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1014_valid : lpqSparseCertificateCheck lpqOrder10Cert1014 = true := by
  decide +kernel

theorem lpqOrder10Cert1014_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1014 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1014_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1014.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1014 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1014 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1014 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1014 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1014 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1014 lpqOrder10Cert1014_semantic_valid) s

theorem lpqOrder10Cert1014_real_primal_bound (x : Fin lpqOrder10Cert1014.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1014 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1014 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1014 lpqOrder10Cert1014_valid x h

def lpqOrder10Cert1015 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2948,
  edges := [(0, 6), (0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 2, 1, 1, 2, 1, 2, 0, 2, 5, 5, 2, 3, 1, 4, 1, 2, 2, 0, 5, 5, 4, 3, 1, 4, 3, 3, 5, 5, 0, 2, 5, 2, 4, 1, 4, 3, 5, 5, 2, 0, 5, 2, 4, 1, 4, 2, 2, 4, 5, 5, 0, 3, 3, 4, 1, 1, 3, 3, 2, 2, 3, 0, 2, 1, 2, 1, 1, 1, 4, 4, 3, 2, 0, 3, 2, 2, 4, 4, 1, 1, 4, 1, 3, 0, 3, 1, 1, 3, 4, 4, 1, 2, 2, 3, 0],
  parents := [0, 7, 7, 8, 8, 9, 0, 0, 6, 0, 7, 1, 7, 8, 8, 9, 0, 1, 6, 1, 7, 7, 2, 8, 8, 9, 0, 2, 6, 0, 6, 7, 7, 3, 8, 9, 8, 0, 3, 0, 6, 7, 7, 8, 4, 9, 8, 0, 4, 0, 9, 9, 7, 8, 8, 5, 0, 0, 6, 5, 6, 7, 7, 8, 8, 9, 6, 0, 6, 0, 7, 7, 7, 8, 8, 9, 0, 7, 6, 0, 6, 7, 7, 8, 8, 9, 8, 0, 8, 0, 9, 9, 7, 8, 8, 9, 0, 0, 6, 9],
  demands := [(1, 8), (2, 5), (2, 8), (3, 7), (3, 9), (4, 7), (4, 9), (5, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1015_valid : lpqSparseCertificateCheck lpqOrder10Cert1015 = true := by
  decide +kernel

theorem lpqOrder10Cert1015_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1015 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1015_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1015.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1015 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1015 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1015 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1015 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1015 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1015 lpqOrder10Cert1015_semantic_valid) s

theorem lpqOrder10Cert1015_real_primal_bound (x : Fin lpqOrder10Cert1015.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1015 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1015 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1015 lpqOrder10Cert1015_valid x h

def lpqOrder10Cert1016 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2949,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 5, 1, 1, 4, 2, 2, 0, 4, 3, 3, 5, 1, 3, 4, 2, 2, 4, 0, 3, 3, 5, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 5, 5, 5, 2, 2, 0, 4, 4, 1, 3, 1, 1, 3, 2, 2, 4, 0, 2, 3, 1, 1, 3, 1, 2, 2, 4, 2, 0, 3, 1, 4, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 6, 7, 9, 9, 8, 0, 0, 3, 6, 6, 1, 7, 9, 9, 8, 1, 0, 3, 6, 7, 6, 2, 9, 9, 8, 0, 2, 3, 7, 6, 6, 7, 3, 8, 8, 9, 9, 3, 3, 6, 6, 7, 8, 4, 8, 9, 9, 4, 4, 6, 6, 7, 8, 8, 5, 9, 9, 5, 3, 6, 6, 7, 9, 9, 8, 6, 0, 3, 6, 7, 6, 7, 9, 9, 8, 0, 7, 3, 7, 6, 6, 7, 8, 8, 8, 9, 9, 8, 3, 6, 6, 7, 9, 9, 8, 9, 9, 3, 9],
  demands := [(0, 8), (1, 2), (1, 8), (2, 8), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (4 : ℚ))), (17, ((25 : ℚ) / (4 : ℚ))), (144, ((25 : ℚ) / (2 : ℚ))), (445, ((25 : ℚ) / (4 : ℚ))), (478, ((25 : ℚ) / (4 : ℚ)))],
  dualUpper := [],
  recordedValue := ((275 : ℚ) / (4 : ℚ))
}
theorem lpqOrder10Cert1016_valid : lpqSparseCertificateCheck lpqOrder10Cert1016 = true := by
  decide +kernel

theorem lpqOrder10Cert1016_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1016 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1016_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1016.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1016 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1016 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1016 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1016 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1016 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1016 lpqOrder10Cert1016_semantic_valid) s

theorem lpqOrder10Cert1016_real_primal_bound (x : Fin lpqOrder10Cert1016.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1016 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1016 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1016 lpqOrder10Cert1016_valid x h

def lpqOrder10Cert1017 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2950,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 4, 2, 2, 0, 4, 3, 3, 3, 1, 3, 4, 2, 2, 4, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 4, 4, 4, 1, 1, 1, 3, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 3, 6, 6, 1, 7, 9, 9, 9, 1, 0, 3, 6, 7, 6, 2, 9, 9, 9, 0, 2, 3, 7, 6, 6, 7, 3, 8, 8, 9, 9, 3, 3, 6, 6, 7, 8, 4, 8, 9, 9, 4, 4, 6, 6, 7, 8, 8, 5, 9, 9, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 3, 6, 7, 6, 7, 9, 9, 9, 0, 7, 3, 7, 6, 6, 7, 8, 8, 8, 9, 9, 8, 3, 6, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(0, 8), (1, 2), (1, 8), (2, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (2 : ℚ))), (2, ((25 : ℚ) / (2 : ℚ))), (412, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert1017_valid : lpqSparseCertificateCheck lpqOrder10Cert1017 = true := by
  decide +kernel

theorem lpqOrder10Cert1017_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1017 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1017_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1017.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1017 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1017 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1017 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1017 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1017 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1017 lpqOrder10Cert1017_semantic_valid) s

theorem lpqOrder10Cert1017_real_primal_bound (x : Fin lpqOrder10Cert1017.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1017 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1017 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1017 lpqOrder10Cert1017_valid x h

def lpqOrder10Cert1018 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2951,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 3, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 2, 4, 4, 0, 2, 2, 3, 3, 3, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 0, 6, 1, 8, 9, 9, 9, 1, 0, 1, 0, 7, 8, 2, 9, 9, 9, 0, 2, 2, 0, 9, 6, 7, 3, 9, 9, 0, 0, 0, 3, 9, 6, 7, 9, 4, 9, 0, 0, 0, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 0, 7, 6, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1018_valid : lpqSparseCertificateCheck lpqOrder10Cert1018 = true := by
  decide +kernel

theorem lpqOrder10Cert1018_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1018 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1018_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1018.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1018 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1018 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1018 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1018 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1018 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1018 lpqOrder10Cert1018_semantic_valid) s

theorem lpqOrder10Cert1018_real_primal_bound (x : Fin lpqOrder10Cert1018.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1018 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1018 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1018 lpqOrder10Cert1018_valid x h

def lpqOrder10Cert1019 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2952,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 9, 8, 8, 3, 8, 9, 1, 2, 3, 3, 9, 8, 8, 8, 4, 9, 1, 2, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 9, 1, 2, 8, 3, 9, 6, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1019_valid : lpqSparseCertificateCheck lpqOrder10Cert1019 = true := by
  decide +kernel

theorem lpqOrder10Cert1019_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1019 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1019_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1019.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1019 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1019 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1019 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1019 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1019 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1019 lpqOrder10Cert1019_semantic_valid) s

theorem lpqOrder10Cert1019_real_primal_bound (x : Fin lpqOrder10Cert1019.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1019 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1019 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1019 lpqOrder10Cert1019_valid x h

def lpqOrder10Cert1020 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2953,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 0, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 5)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1020_valid : lpqSparseCertificateCheck lpqOrder10Cert1020 = true := by
  decide +kernel

theorem lpqOrder10Cert1020_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1020 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1020_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1020.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1020 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1020 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1020 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1020 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1020 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1020 lpqOrder10Cert1020_semantic_valid) s

theorem lpqOrder10Cert1020_real_primal_bound (x : Fin lpqOrder10Cert1020.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1020 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1020 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1020 lpqOrder10Cert1020_valid x h

def lpqOrder10Cert1021 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2954,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 4, 4, 4, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 4, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 5, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 7, 9, 9, 9, 1, 0, 0, 1, 7, 6, 2, 8, 8, 8, 0, 2, 0, 1, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 9, 7, 8, 4, 8, 0, 0, 4, 4, 8, 9, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 6, 7, 8, 8, 8, 0, 7, 0, 1, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 6, 9, 7, 9, 9, 9, 1, 0, 3, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1021_valid : lpqSparseCertificateCheck lpqOrder10Cert1021 = true := by
  decide +kernel

theorem lpqOrder10Cert1021_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1021 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1021_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1021.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1021 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1021 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1021 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1021 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1021 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1021 lpqOrder10Cert1021_semantic_valid) s

theorem lpqOrder10Cert1021_real_primal_bound (x : Fin lpqOrder10Cert1021.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1021 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1021 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1021 lpqOrder10Cert1021_valid x h

def lpqOrder10Cert1022 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2955,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 3, 1, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 0, 0, 1, 7, 6, 2, 8, 8, 8, 0, 2, 0, 0, 8, 9, 7, 3, 8, 8, 0, 0, 3, 3, 8, 9, 7, 8, 4, 8, 0, 0, 4, 4, 8, 9, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1022_valid : lpqSparseCertificateCheck lpqOrder10Cert1022 = true := by
  decide +kernel

theorem lpqOrder10Cert1022_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1022 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1022_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1022.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1022 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1022 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1022 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1022 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1022 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1022 lpqOrder10Cert1022_semantic_valid) s

theorem lpqOrder10Cert1022_real_primal_bound (x : Fin lpqOrder10Cert1022.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1022 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1022 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1022 lpqOrder10Cert1022_valid x h

def lpqOrder10Cert1023 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2956,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 9, 9, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 9, 9, 8, 4, 8, 0, 0, 4, 4, 8, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 6, 7, 8, 8, 8, 0, 7, 0, 2, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 6, 9, 9, 9, 9, 9, 1, 2, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1023_valid : lpqSparseCertificateCheck lpqOrder10Cert1023 = true := by
  decide +kernel

theorem lpqOrder10Cert1023_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1023 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1023_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1023.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1023 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1023 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1023 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1023 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1023 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1023 lpqOrder10Cert1023_semantic_valid) s

theorem lpqOrder10Cert1023_real_primal_bound (x : Fin lpqOrder10Cert1023.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1023 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1023 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1023 lpqOrder10Cert1023_valid x h

def lpqOrder10Cert1024 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2957,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 0, 0, 1, 7, 9, 2, 9, 9, 9, 0, 2, 0, 2, 8, 9, 9, 3, 8, 8, 0, 0, 3, 3, 8, 9, 9, 8, 4, 8, 0, 0, 4, 4, 8, 9, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 6, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1024_valid : lpqSparseCertificateCheck lpqOrder10Cert1024 = true := by
  decide +kernel

theorem lpqOrder10Cert1024_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1024 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1024_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1024.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1024 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1024 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1024 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1024 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1024 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1024 lpqOrder10Cert1024_semantic_valid) s

theorem lpqOrder10Cert1024_real_primal_bound (x : Fin lpqOrder10Cert1024.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1024 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1024 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1024 lpqOrder10Cert1024_valid x h

def lpqOrder10Cert1025 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2963,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 2, 3, 5, 3, 1, 4, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 5, 2, 0, 2, 4, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 1, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 6, 9, 8, 9, 4, 9, 1, 0, 1, 4, 6, 9, 8, 9, 9, 5, 1, 0, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 1, 7, 6, 7, 8, 9, 9, 0, 7, 0, 1, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 6, 9, 8, 9, 9, 9, 1, 0, 1, 9],
  demands := [(0, 4), (0, 5), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1025_valid : lpqSparseCertificateCheck lpqOrder10Cert1025 = true := by
  decide +kernel

theorem lpqOrder10Cert1025_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1025 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1025_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1025.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1025 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1025 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1025 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1025 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1025 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1025 lpqOrder10Cert1025_semantic_valid) s

theorem lpqOrder10Cert1025_real_primal_bound (x : Fin lpqOrder10Cert1025.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1025 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1025 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1025 lpqOrder10Cert1025_valid x h

def lpqOrder10Cert1026 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2964,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 1, 6, 8, 8, 3, 8, 9, 1, 2, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 4, 6, 9, 8, 9, 9, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 8, 8, 9, 0, 7, 2, 1, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 6, 9, 8, 9, 9, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1026_valid : lpqSparseCertificateCheck lpqOrder10Cert1026 = true := by
  decide +kernel

theorem lpqOrder10Cert1026_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1026 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1026_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1026.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1026 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1026 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1026 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1026 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1026 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1026 lpqOrder10Cert1026_semantic_valid) s

theorem lpqOrder10Cert1026_real_primal_bound (x : Fin lpqOrder10Cert1026.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1026 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1026 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1026 lpqOrder10Cert1026_valid x h

def lpqOrder10Cert1027 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2965,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 1, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 6, 9, 8, 9, 9, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 6, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 8, 9, 9, 9, 1, 0, 1, 9],
  demands := [(0, 5), (2, 5), (7, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1027_valid : lpqSparseCertificateCheck lpqOrder10Cert1027 = true := by
  decide +kernel

theorem lpqOrder10Cert1027_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1027 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1027_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1027.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1027 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1027 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1027 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1027 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1027 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1027 lpqOrder10Cert1027_semantic_valid) s

theorem lpqOrder10Cert1027_real_primal_bound (x : Fin lpqOrder10Cert1027.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1027 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1027 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1027 lpqOrder10Cert1027_valid x h

def lpqOrder10Cert1028 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2966,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 6, 6, 6, 3, 1, 5, 5, 4, 2, 6, 0, 2, 2, 3, 5, 1, 1, 4, 2, 6, 2, 0, 2, 3, 5, 1, 1, 4, 2, 6, 2, 2, 0, 3, 5, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 5, 5, 5, 2, 0, 4, 4, 3, 1, 5, 1, 1, 1, 2, 4, 0, 2, 3, 1, 5, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 1, 1, 6, 1, 7, 8, 8, 8, 1, 0, 1, 1, 7, 6, 2, 8, 8, 8, 0, 2, 1, 1, 6, 8, 7, 3, 8, 8, 1, 0, 3, 3, 6, 8, 7, 8, 4, 8, 1, 0, 4, 4, 6, 8, 7, 8, 8, 5, 1, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 1, 1, 7, 6, 7, 8, 8, 8, 0, 7, 1, 1, 6, 8, 7, 8, 8, 8, 1, 0, 8, 1, 6, 9, 7, 9, 9, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1028_valid : lpqSparseCertificateCheck lpqOrder10Cert1028 = true := by
  decide +kernel

theorem lpqOrder10Cert1028_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1028 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1028_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1028.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1028 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1028 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1028 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1028 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1028 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1028 lpqOrder10Cert1028_semantic_valid) s

theorem lpqOrder10Cert1028_real_primal_bound (x : Fin lpqOrder10Cert1028.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1028 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1028 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1028 lpqOrder10Cert1028_valid x h

def lpqOrder10Cert1029 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2967,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 4, 3, 1, 5, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 1, 2, 4, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 1, 7, 6, 2, 9, 9, 9, 0, 2, 1, 0, 9, 8, 7, 3, 8, 8, 1, 0, 3, 3, 9, 8, 7, 8, 4, 8, 1, 0, 4, 4, 9, 8, 7, 8, 8, 5, 1, 0, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 1, 0, 6, 8, 7, 8, 8, 8, 1, 0, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1029_valid : lpqSparseCertificateCheck lpqOrder10Cert1029 = true := by
  decide +kernel

theorem lpqOrder10Cert1029_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1029 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1029_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1029.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1029 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1029 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1029 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1029 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1029 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1029 lpqOrder10Cert1029_semantic_valid) s

theorem lpqOrder10Cert1029_real_primal_bound (x : Fin lpqOrder10Cert1029.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1029 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1029 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1029 lpqOrder10Cert1029_valid x h

def lpqOrder10Cert1030 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2968,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 1, 2, 4, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 1, 2, 6, 1, 7, 8, 8, 8, 1, 0, 1, 3, 7, 6, 2, 9, 9, 9, 0, 2, 3, 2, 6, 8, 9, 3, 8, 8, 1, 2, 3, 3, 6, 8, 9, 8, 4, 8, 1, 2, 4, 4, 6, 8, 9, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 1, 2, 7, 6, 7, 9, 9, 9, 0, 7, 1, 2, 6, 8, 9, 8, 8, 8, 1, 0, 8, 3, 7, 8, 9, 9, 9, 9, 0, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(413, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1030_valid : lpqSparseCertificateCheck lpqOrder10Cert1030 = true := by
  decide +kernel

theorem lpqOrder10Cert1030_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1030 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1030_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1030.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1030 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1030 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1030 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1030 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1030 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1030 lpqOrder10Cert1030_semantic_valid) s

theorem lpqOrder10Cert1030_real_primal_bound (x : Fin lpqOrder10Cert1030.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1030 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1030 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1030 lpqOrder10Cert1030_valid x h

def lpqOrder10Cert1031 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2969,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 1, 2, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 0, 7, 6, 2, 9, 9, 9, 0, 2, 3, 2, 9, 8, 9, 3, 8, 8, 1, 0, 3, 3, 9, 8, 9, 8, 4, 8, 1, 0, 4, 4, 9, 8, 9, 8, 8, 5, 1, 0, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 1, 0, 6, 8, 9, 8, 8, 8, 1, 0, 8, 3, 9, 6, 9, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 2), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1031_valid : lpqSparseCertificateCheck lpqOrder10Cert1031 = true := by
  decide +kernel

theorem lpqOrder10Cert1031_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1031 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1031_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1031.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1031 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1031 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1031 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1031 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1031 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1031 lpqOrder10Cert1031_semantic_valid) s

theorem lpqOrder10Cert1031_real_primal_bound (x : Fin lpqOrder10Cert1031.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1031 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1031 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1031 lpqOrder10Cert1031_valid x h

def lpqOrder10Cert1032 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2970,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 1, 2, 4, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 1, 1, 6, 1, 9, 8, 8, 8, 1, 0, 1, 1, 7, 9, 2, 9, 9, 9, 0, 2, 1, 2, 6, 8, 9, 3, 8, 8, 1, 2, 3, 3, 6, 8, 9, 8, 4, 8, 1, 2, 4, 4, 6, 8, 9, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 1, 1, 7, 6, 7, 9, 9, 9, 0, 7, 1, 2, 6, 8, 9, 8, 8, 8, 1, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(445, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1032_valid : lpqSparseCertificateCheck lpqOrder10Cert1032 = true := by
  decide +kernel

theorem lpqOrder10Cert1032_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1032 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1032_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1032.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1032 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1032 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1032 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1032 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1032 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1032 lpqOrder10Cert1032_semantic_valid) s

theorem lpqOrder10Cert1032_real_primal_bound (x : Fin lpqOrder10Cert1032.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1032 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1032 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1032 lpqOrder10Cert1032_valid x h

def lpqOrder10Cert1033 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2971,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 4, 2, 3, 1, 3, 1, 1, 1, 2, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 9, 8, 8, 8, 1, 0, 1, 1, 7, 9, 2, 9, 9, 9, 0, 2, 1, 2, 9, 8, 9, 3, 8, 8, 1, 0, 3, 3, 9, 8, 9, 8, 4, 8, 1, 0, 4, 4, 9, 8, 9, 8, 8, 5, 1, 0, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 1, 0, 6, 8, 9, 8, 8, 8, 1, 0, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1033_valid : lpqSparseCertificateCheck lpqOrder10Cert1033 = true := by
  decide +kernel

theorem lpqOrder10Cert1033_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1033 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1033_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1033.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1033 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1033 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1033 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1033 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1033 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1033 lpqOrder10Cert1033_semantic_valid) s

theorem lpqOrder10Cert1033_real_primal_bound (x : Fin lpqOrder10Cert1033.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1033 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1033 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1033 lpqOrder10Cert1033_valid x h

def lpqOrder10Cert1034 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2977,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 0, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 6, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1034_valid : lpqSparseCertificateCheck lpqOrder10Cert1034 = true := by
  decide +kernel

theorem lpqOrder10Cert1034_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1034 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1034_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1034.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1034 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1034 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1034 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1034 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1034 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1034 lpqOrder10Cert1034_semantic_valid) s

theorem lpqOrder10Cert1034_real_primal_bound (x : Fin lpqOrder10Cert1034.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1034 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1034 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1034 lpqOrder10Cert1034_valid x h

def lpqOrder10Cert1035 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2978,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 1, 7, 6, 2, 8, 8, 8, 0, 2, 0, 0, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1035_valid : lpqSparseCertificateCheck lpqOrder10Cert1035 = true := by
  decide +kernel

theorem lpqOrder10Cert1035_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1035 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1035_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1035.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1035 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1035 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1035 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1035 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1035 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1035 lpqOrder10Cert1035_semantic_valid) s

theorem lpqOrder10Cert1035_real_primal_bound (x : Fin lpqOrder10Cert1035.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1035 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1035 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1035 lpqOrder10Cert1035_valid x h

def lpqOrder10Cert1036 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2979,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 7, 8, 8, 8, 1, 0, 1, 0, 7, 6, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1036_valid : lpqSparseCertificateCheck lpqOrder10Cert1036 = true := by
  decide +kernel

theorem lpqOrder10Cert1036_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1036 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1036_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1036.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1036 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1036 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1036 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1036 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1036 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1036 lpqOrder10Cert1036_semantic_valid) s

theorem lpqOrder10Cert1036_real_primal_bound (x : Fin lpqOrder10Cert1036.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1036 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1036 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1036 lpqOrder10Cert1036_valid x h

def lpqOrder10Cert1037 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2980,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 9, 8, 8, 8, 1, 0, 1, 1, 7, 9, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 6, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 7, 8, 8, 8, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1037_valid : lpqSparseCertificateCheck lpqOrder10Cert1037 = true := by
  decide +kernel

theorem lpqOrder10Cert1037_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1037 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1037_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1037.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1037 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1037 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1037 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1037 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1037 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1037 lpqOrder10Cert1037_semantic_valid) s

theorem lpqOrder10Cert1037_real_primal_bound (x : Fin lpqOrder10Cert1037.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1037 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1037 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1037 lpqOrder10Cert1037_valid x h

def lpqOrder10Cert1038 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2981,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 9, 8, 8, 8, 1, 0, 1, 1, 7, 9, 2, 9, 9, 9, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 9, 8, 4, 8, 0, 0, 4, 4, 8, 8, 9, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 7, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1038_valid : lpqSparseCertificateCheck lpqOrder10Cert1038 = true := by
  decide +kernel

theorem lpqOrder10Cert1038_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1038 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1038_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1038.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1038 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1038 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1038 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1038 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1038 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1038 lpqOrder10Cert1038_semantic_valid) s

theorem lpqOrder10Cert1038_real_primal_bound (x : Fin lpqOrder10Cert1038.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1038 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1038 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1038 lpqOrder10Cert1038_valid x h

def lpqOrder10Cert1039 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2984,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 1, 1, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 8, 8, 8, 0, 2, 2, 2, 6, 8, 8, 3, 8, 8, 1, 2, 3, 3, 6, 8, 8, 8, 4, 8, 1, 2, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 1, 1, 7, 6, 7, 8, 8, 8, 0, 7, 2, 2, 6, 8, 8, 8, 8, 8, 1, 2, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(511, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1039_valid : lpqSparseCertificateCheck lpqOrder10Cert1039 = true := by
  decide +kernel

theorem lpqOrder10Cert1039_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1039 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1039_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1039.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1039 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1039 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1039 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1039 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1039 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1039 lpqOrder10Cert1039_semantic_valid) s

theorem lpqOrder10Cert1039_real_primal_bound (x : Fin lpqOrder10Cert1039.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1039 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1039 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1039 lpqOrder10Cert1039_valid x h

def lpqOrder10Cert1040 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2985,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 8, 8, 8, 0, 2, 2, 2, 9, 8, 8, 3, 8, 8, 1, 2, 3, 3, 9, 8, 8, 8, 4, 8, 1, 2, 4, 4, 9, 8, 8, 8, 8, 5, 1, 2, 5, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 8, 8, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1040_valid : lpqSparseCertificateCheck lpqOrder10Cert1040 = true := by
  decide +kernel

theorem lpqOrder10Cert1040_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1040 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1040_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1040.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1040 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1040 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1040 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1040 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1040 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1040 lpqOrder10Cert1040_semantic_valid) s

theorem lpqOrder10Cert1040_real_primal_bound (x : Fin lpqOrder10Cert1040.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1040 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1040 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1040 lpqOrder10Cert1040_valid x h

def lpqOrder10Cert1041 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2986,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 8, 8, 8, 0, 2, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 0, 0, 7, 6, 7, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1041_valid : lpqSparseCertificateCheck lpqOrder10Cert1041 = true := by
  decide +kernel

theorem lpqOrder10Cert1041_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1041 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1041_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1041.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1041 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1041 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1041 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1041 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1041 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1041 lpqOrder10Cert1041_semantic_valid) s

theorem lpqOrder10Cert1041_real_primal_bound (x : Fin lpqOrder10Cert1041.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1041 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1041 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1041 lpqOrder10Cert1041_valid x h

def lpqOrder10Cert1042 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3035,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 4, 2, 4, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 4, 2, 1, 1, 1, 3, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 7, 6, 1, 7, 8, 8, 8, 1, 0, 6, 7, 7, 6, 2, 9, 9, 9, 0, 2, 6, 7, 6, 6, 7, 3, 8, 8, 8, 9, 3, 3, 6, 6, 7, 8, 4, 8, 8, 9, 4, 4, 6, 6, 7, 8, 8, 5, 8, 9, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 7, 7, 6, 7, 9, 9, 9, 0, 7, 6, 7, 6, 6, 7, 8, 8, 8, 8, 9, 8, 3, 7, 6, 7, 9, 9, 9, 8, 9, 3, 9],
  demands := [(1, 2), (1, 9), (2, 8)],
  weights := [25, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1042_valid : lpqSparseCertificateCheck lpqOrder10Cert1042 = true := by
  decide +kernel

theorem lpqOrder10Cert1042_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1042 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1042_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1042.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1042 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1042 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1042 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1042 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1042 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1042 lpqOrder10Cert1042_semantic_valid) s

theorem lpqOrder10Cert1042_real_primal_bound (x : Fin lpqOrder10Cert1042.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1042 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1042 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1042 lpqOrder10Cert1042_valid x h

def lpqOrder10Cert1043 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3037,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 4, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 4, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 0, 6, 6, 7, 6, 2, 9, 9, 9, 0, 2, 6, 7, 6, 6, 7, 3, 8, 8, 8, 9, 3, 3, 6, 6, 7, 8, 4, 8, 8, 9, 4, 4, 6, 6, 7, 8, 8, 5, 8, 9, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 6, 7, 9, 9, 9, 0, 7, 6, 7, 6, 6, 7, 8, 8, 8, 8, 9, 8, 3, 6, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(1, 2), (2, 8)],
  weights := [25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1043_valid : lpqSparseCertificateCheck lpqOrder10Cert1043 = true := by
  decide +kernel

theorem lpqOrder10Cert1043_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1043 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1043_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1043.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1043 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1043 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1043 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1043 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1043 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1043 lpqOrder10Cert1043_semantic_valid) s

theorem lpqOrder10Cert1043_real_primal_bound (x : Fin lpqOrder10Cert1043.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1043 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1043 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1043 lpqOrder10Cert1043_valid x h

def lpqOrder10Cert1044 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3047,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 8, 9, 9, 0, 2, 2, 7, 8, 8, 8, 3, 9, 9, 0, 0, 3, 6, 6, 6, 7, 8, 4, 9, 9, 9, 0, 4, 6, 6, 7, 8, 9, 5, 9, 9, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 6, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 6, 6, 6, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(280, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1044_valid : lpqSparseCertificateCheck lpqOrder10Cert1044 = true := by
  decide +kernel

theorem lpqOrder10Cert1044_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1044 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1044_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1044.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1044 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1044 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1044 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1044 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1044 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1044 lpqOrder10Cert1044_semantic_valid) s

theorem lpqOrder10Cert1044_real_primal_bound (x : Fin lpqOrder10Cert1044.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1044 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1044 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1044 lpqOrder10Cert1044_valid x h

def lpqOrder10Cert1045 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3056,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 1, 3, 3, 3, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 6, 6, 1, 7, 8, 8, 9, 1, 0, 6, 6, 7, 6, 2, 8, 8, 9, 0, 2, 7, 7, 6, 6, 7, 3, 8, 9, 8, 8, 3, 3, 6, 6, 7, 8, 4, 9, 8, 8, 4, 3, 6, 6, 7, 9, 8, 5, 9, 9, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 6, 7, 6, 7, 8, 8, 9, 0, 7, 7, 7, 6, 6, 7, 8, 8, 9, 8, 8, 8, 3, 6, 6, 7, 9, 8, 9, 9, 9, 3, 9],
  demands := [(1, 2), (4, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1045_valid : lpqSparseCertificateCheck lpqOrder10Cert1045 = true := by
  decide +kernel

theorem lpqOrder10Cert1045_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1045 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1045_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1045.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1045 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1045 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1045 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1045 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1045 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1045 lpqOrder10Cert1045_semantic_valid) s

theorem lpqOrder10Cert1045_real_primal_bound (x : Fin lpqOrder10Cert1045.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1045 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1045 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1045 lpqOrder10Cert1045_valid x h

def lpqOrder10Cert1046 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3057,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 3, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 6, 6, 1, 7, 8, 8, 9, 1, 0, 6, 6, 7, 6, 2, 8, 8, 9, 0, 2, 7, 7, 6, 6, 7, 3, 8, 9, 8, 8, 3, 3, 6, 6, 7, 8, 4, 9, 8, 8, 4, 4, 6, 6, 7, 9, 9, 5, 9, 9, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 6, 7, 6, 7, 8, 8, 9, 0, 7, 7, 7, 6, 6, 7, 8, 8, 9, 8, 8, 8, 3, 6, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1046_valid : lpqSparseCertificateCheck lpqOrder10Cert1046 = true := by
  decide +kernel

theorem lpqOrder10Cert1046_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1046 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1046_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1046.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1046 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1046 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1046 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1046 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1046 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1046 lpqOrder10Cert1046_semantic_valid) s

theorem lpqOrder10Cert1046_real_primal_bound (x : Fin lpqOrder10Cert1046.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1046 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1046 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1046 lpqOrder10Cert1046_valid x h

def lpqOrder10Cert1047 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3058,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 8, 9, 9, 0, 2, 2, 7, 8, 8, 8, 3, 9, 9, 0, 0, 3, 8, 6, 6, 7, 8, 4, 9, 9, 9, 9, 4, 6, 6, 7, 8, 9, 5, 9, 9, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 6, 7, 6, 7, 8, 9, 9, 0, 7, 0, 7, 8, 8, 8, 8, 9, 9, 0, 0, 8, 8, 6, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1047_valid : lpqSparseCertificateCheck lpqOrder10Cert1047 = true := by
  decide +kernel

theorem lpqOrder10Cert1047_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1047 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1047_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1047.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1047 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1047 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1047 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1047 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1047 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1047 lpqOrder10Cert1047_semantic_valid) s

theorem lpqOrder10Cert1047_real_primal_bound (x : Fin lpqOrder10Cert1047.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1047 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1047 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1047 lpqOrder10Cert1047_valid x h

def lpqOrder10Cert1048 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3064,
  edges := [(0, 6), (0, 7), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 1, 2, 2, 2, 1, 1, 1, 1, 1, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 6, 6, 6, 1, 7, 8, 8, 8, 1, 0, 6, 6, 7, 6, 2, 8, 8, 8, 0, 2, 7, 7, 6, 6, 7, 3, 8, 8, 8, 8, 3, 3, 6, 6, 7, 8, 4, 8, 8, 8, 4, 4, 6, 6, 7, 8, 8, 5, 8, 8, 5, 5, 6, 6, 7, 8, 8, 8, 6, 0, 6, 6, 7, 6, 7, 8, 8, 8, 0, 7, 7, 7, 6, 6, 7, 8, 8, 8, 8, 8, 8, 3, 6, 6, 7, 9, 9, 9, 9, 9, 3, 9],
  demands := [(1, 2)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1048_valid : lpqSparseCertificateCheck lpqOrder10Cert1048 = true := by
  decide +kernel

theorem lpqOrder10Cert1048_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1048 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1048_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1048.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1048 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1048 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1048 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1048 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1048 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1048 lpqOrder10Cert1048_semantic_valid) s

theorem lpqOrder10Cert1048_real_primal_bound (x : Fin lpqOrder10Cert1048.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1048 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1048 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1048 lpqOrder10Cert1048_valid x h

def lpqOrder10Cert1049 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3069,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 2, 4, 4, 0, 2, 2, 3, 3, 3, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 1, 0, 7, 7, 2, 9, 9, 9, 0, 2, 2, 0, 9, 6, 7, 3, 9, 9, 0, 0, 0, 3, 9, 6, 7, 9, 4, 9, 0, 0, 0, 4, 9, 6, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 0, 7, 7, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1049_valid : lpqSparseCertificateCheck lpqOrder10Cert1049 = true := by
  decide +kernel

theorem lpqOrder10Cert1049_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1049 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1049_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1049.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1049 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1049 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1049 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1049 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1049 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1049 lpqOrder10Cert1049_semantic_valid) s

theorem lpqOrder10Cert1049_real_primal_bound (x : Fin lpqOrder10Cert1049.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1049 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1049 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1049 lpqOrder10Cert1049_valid x h

def lpqOrder10Cert1050 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3070,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 2, 0, 9, 9, 7, 3, 9, 9, 0, 0, 0, 3, 9, 9, 7, 9, 4, 9, 0, 0, 0, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 0, 7, 7, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1050_valid : lpqSparseCertificateCheck lpqOrder10Cert1050 = true := by
  decide +kernel

theorem lpqOrder10Cert1050_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1050 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1050_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1050.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1050 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1050 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1050 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1050 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1050 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1050 lpqOrder10Cert1050_semantic_valid) s

theorem lpqOrder10Cert1050_real_primal_bound (x : Fin lpqOrder10Cert1050.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1050 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1050 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1050 lpqOrder10Cert1050_valid x h

def lpqOrder10Cert1051 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3071,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 1, 3, 2, 0, 2, 4, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 2, 2, 5, 3, 3, 1, 4, 4, 2, 2, 0, 2, 5, 3, 3, 1, 4, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 2, 4, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 3, 1, 1, 1, 1, 4, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 2, 6, 1, 7, 9, 9, 9, 1, 1, 1, 2, 7, 7, 2, 9, 9, 9, 0, 2, 2, 2, 7, 7, 9, 3, 9, 9, 0, 2, 2, 3, 7, 7, 9, 9, 4, 9, 0, 2, 2, 4, 7, 7, 9, 9, 9, 5, 0, 2, 2, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 2, 7, 7, 7, 9, 9, 9, 0, 7, 0, 2, 8, 8, 8, 9, 9, 9, 0, 0, 8, 2, 7, 7, 9, 9, 9, 9, 0, 2, 2, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1051_valid : lpqSparseCertificateCheck lpqOrder10Cert1051 = true := by
  decide +kernel

theorem lpqOrder10Cert1051_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1051 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1051_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1051.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1051 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1051 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1051 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1051 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1051 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1051 lpqOrder10Cert1051_semantic_valid) s

theorem lpqOrder10Cert1051_real_primal_bound (x : Fin lpqOrder10Cert1051.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1051 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1051 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1051 lpqOrder10Cert1051_valid x h

def lpqOrder10Cert1052 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3072,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 4, 4, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 3, 1, 2, 4, 2, 2, 0, 2, 3, 3, 3, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 1, 0, 7, 7, 2, 9, 9, 9, 0, 2, 2, 2, 9, 6, 9, 3, 9, 9, 0, 0, 0, 3, 9, 6, 9, 9, 4, 9, 0, 0, 0, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 0, 7, 7, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1052_valid : lpqSparseCertificateCheck lpqOrder10Cert1052 = true := by
  decide +kernel

theorem lpqOrder10Cert1052_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1052 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1052_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1052.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1052 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1052 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1052 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1052 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1052 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1052 lpqOrder10Cert1052_semantic_valid) s

theorem lpqOrder10Cert1052_real_primal_bound (x : Fin lpqOrder10Cert1052.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1052 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1052 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1052 lpqOrder10Cert1052_valid x h

def lpqOrder10Cert1053 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3073,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 0, 6, 1, 7, 9, 9, 9, 1, 1, 1, 1, 7, 7, 2, 9, 9, 9, 0, 2, 2, 2, 9, 9, 9, 3, 9, 9, 0, 0, 0, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 0, 7, 7, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1053_valid : lpqSparseCertificateCheck lpqOrder10Cert1053 = true := by
  decide +kernel

theorem lpqOrder10Cert1053_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1053 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1053_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1053.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1053 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1053 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1053 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1053 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1053 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1053 lpqOrder10Cert1053_semantic_valid) s

theorem lpqOrder10Cert1053_real_primal_bound (x : Fin lpqOrder10Cert1053.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1053 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1053 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1053 lpqOrder10Cert1053_valid x h

def lpqOrder10Cert1054 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3080,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 0, 0, 8, 8, 7, 3, 9, 9, 0, 0, 3, 0, 9, 9, 7, 8, 4, 9, 0, 0, 0, 4, 9, 9, 7, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 7, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 8, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (4, ((25 : ℚ) / (2 : ℚ))), (6, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1054_valid : lpqSparseCertificateCheck lpqOrder10Cert1054 = true := by
  decide +kernel

theorem lpqOrder10Cert1054_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1054 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1054_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1054.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1054 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1054 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1054 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1054 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1054 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1054 lpqOrder10Cert1054_semantic_valid) s

theorem lpqOrder10Cert1054_real_primal_bound (x : Fin lpqOrder10Cert1054.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1054 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1054 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1054 lpqOrder10Cert1054_valid x h

def lpqOrder10Cert1055 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 3081,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 2, 2, 3, 1, 3, 1, 2, 2, 4, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 7, 8, 9, 9, 1, 1, 1, 1, 7, 7, 2, 8, 9, 9, 0, 2, 0, 2, 8, 8, 7, 3, 9, 9, 0, 0, 3, 0, 9, 9, 9, 8, 4, 9, 0, 0, 0, 4, 9, 9, 9, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 7, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 7, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert1055_valid : lpqSparseCertificateCheck lpqOrder10Cert1055 = true := by
  decide +kernel

theorem lpqOrder10Cert1055_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert1055 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert1055_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert1055.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1055 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert1055 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert1055 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert1055 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert1055 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert1055 lpqOrder10Cert1055_semantic_valid) s

theorem lpqOrder10Cert1055_real_primal_bound (x : Fin lpqOrder10Cert1055.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert1055 x) :
    lpqSparsePrimalObjective lpqOrder10Cert1055 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert1055 lpqOrder10Cert1055_valid x h

end Erdos23
