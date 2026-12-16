module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0192 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 660,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 3, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 7, 7, 1, 7, 8, 9, 9, 9, 1, 1, 7, 7, 7, 2, 8, 9, 9, 9, 2, 0, 7, 8, 8, 7, 3, 9, 9, 9, 0, 3, 8, 7, 7, 7, 8, 4, 9, 9, 9, 9, 4, 7, 7, 7, 8, 9, 5, 9, 9, 9, 5, 7, 7, 7, 8, 9, 9, 6, 9, 9, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 7, 8, 8, 7, 8, 9, 9, 9, 0, 8, 8, 7, 7, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [(2, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0192_valid : lpqSparseCertificateCheck lpqOrder10Cert0192 = true := by
  decide +kernel

theorem lpqOrder10Cert0192_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0192 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0192_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0192.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0192 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0192 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0192 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0192 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0192 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0192 lpqOrder10Cert0192_semantic_valid) s

theorem lpqOrder10Cert0192_real_primal_bound (x : Fin lpqOrder10Cert0192.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0192 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0192 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0192 lpqOrder10Cert0192_valid x h

def lpqOrder10Cert0193 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 667,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 4, 4, 4, 1, 1, 3, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 2, 4, 4, 0, 2, 2, 3, 3, 1, 2, 2, 4, 4, 2, 0, 2, 3, 3, 1, 2, 2, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 1, 7, 7, 2, 8, 9, 9, 9, 2, 2, 0, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 9, 7, 8, 4, 9, 9, 0, 0, 4, 9, 9, 7, 8, 9, 5, 9, 0, 0, 5, 9, 9, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0193_valid : lpqSparseCertificateCheck lpqOrder10Cert0193 = true := by
  decide +kernel

theorem lpqOrder10Cert0193_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0193 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0193_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0193.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0193 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0193 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0193 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0193 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0193 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0193 lpqOrder10Cert0193_semantic_valid) s

theorem lpqOrder10Cert0193_real_primal_bound (x : Fin lpqOrder10Cert0193.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0193 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0193 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0193 lpqOrder10Cert0193_valid x h

def lpqOrder10Cert0194 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 668,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 2, 2, 4, 0, 2, 2, 3, 3, 1, 2, 2, 2, 4, 2, 0, 2, 3, 3, 1, 2, 2, 2, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 1, 7, 7, 2, 8, 9, 9, 9, 2, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 9, 9, 8, 4, 9, 9, 0, 0, 4, 9, 9, 9, 8, 9, 5, 9, 0, 0, 5, 9, 9, 9, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 8, 9, 9, 9, 0, 0, 9],
  demands := [(3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0194_valid : lpqSparseCertificateCheck lpqOrder10Cert0194 = true := by
  decide +kernel

theorem lpqOrder10Cert0194_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0194 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0194_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0194.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0194 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0194 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0194 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0194 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0194 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0194 lpqOrder10Cert0194_semantic_valid) s

theorem lpqOrder10Cert0194_real_primal_bound (x : Fin lpqOrder10Cert0194.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0194 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0194 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0194 lpqOrder10Cert0194_valid x h

def lpqOrder10Cert0195 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 669,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 4, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 2, 2, 3, 3, 1, 2, 4, 4, 2, 2, 0, 2, 3, 3, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 0, 7, 7, 2, 8, 9, 9, 9, 2, 2, 0, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 9, 7, 7, 9, 4, 9, 9, 0, 0, 4, 9, 7, 7, 9, 9, 5, 9, 0, 0, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0195_valid : lpqSparseCertificateCheck lpqOrder10Cert0195 = true := by
  decide +kernel

theorem lpqOrder10Cert0195_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0195 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0195_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0195.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0195 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0195 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0195 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0195 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0195 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0195 lpqOrder10Cert0195_semantic_valid) s

theorem lpqOrder10Cert0195_real_primal_bound (x : Fin lpqOrder10Cert0195.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0195 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0195 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0195 lpqOrder10Cert0195_valid x h

def lpqOrder10Cert0196 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 670,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 4, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 3, 1, 2, 2, 4, 2, 2, 0, 2, 3, 3, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 1, 7, 7, 2, 8, 9, 9, 9, 2, 2, 0, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 9, 9, 7, 9, 4, 9, 9, 0, 0, 4, 9, 9, 7, 9, 9, 5, 9, 0, 0, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0196_valid : lpqSparseCertificateCheck lpqOrder10Cert0196 = true := by
  decide +kernel

theorem lpqOrder10Cert0196_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0196 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0196_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0196.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0196 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0196 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0196 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0196 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0196 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0196 lpqOrder10Cert0196_semantic_valid) s

theorem lpqOrder10Cert0196_real_primal_bound (x : Fin lpqOrder10Cert0196.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0196 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0196 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0196 lpqOrder10Cert0196_valid x h

def lpqOrder10Cert0197 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 671,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 3, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 1, 7, 7, 2, 8, 9, 9, 9, 2, 2, 2, 8, 8, 8, 3, 9, 9, 9, 0, 3, 3, 9, 9, 9, 9, 4, 9, 9, 0, 0, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0197_valid : lpqSparseCertificateCheck lpqOrder10Cert0197 = true := by
  decide +kernel

theorem lpqOrder10Cert0197_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0197 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0197_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0197.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0197 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0197 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0197 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0197 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0197 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0197 lpqOrder10Cert0197_semantic_valid) s

theorem lpqOrder10Cert0197_real_primal_bound (x : Fin lpqOrder10Cert0197.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0197 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0197 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0197 lpqOrder10Cert0197_valid x h

def lpqOrder10Cert0198 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 673,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 5, 5, 5, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 3, 3, 5, 2, 0, 2, 2, 4, 1, 3, 3, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 4, 4, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 7, 7, 1, 7, 8, 9, 9, 9, 1, 1, 7, 7, 7, 2, 8, 9, 9, 9, 2, 2, 7, 8, 8, 8, 3, 9, 9, 9, 0, 3, 7, 7, 7, 7, 8, 4, 9, 9, 9, 0, 4, 7, 7, 7, 8, 9, 5, 9, 9, 0, 5, 7, 7, 7, 8, 9, 9, 6, 9, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 7, 8, 8, 8, 8, 9, 9, 9, 0, 8, 7, 7, 7, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0198_valid : lpqSparseCertificateCheck lpqOrder10Cert0198 = true := by
  decide +kernel

theorem lpqOrder10Cert0198_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0198 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0198_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0198.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0198 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0198 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0198 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0198 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0198 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0198 lpqOrder10Cert0198_semantic_valid) s

theorem lpqOrder10Cert0198_real_primal_bound (x : Fin lpqOrder10Cert0198.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0198 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0198 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0198 lpqOrder10Cert0198_valid x h

def lpqOrder10Cert0199 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 686,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 4, 4, 0, 2, 4, 4, 3, 1, 3, 2, 4, 4, 2, 0, 4, 4, 3, 1, 3, 2, 2, 4, 4, 4, 0, 2, 3, 3, 1, 2, 2, 4, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 0, 8, 7, 7, 3, 8, 9, 9, 0, 3, 0, 8, 7, 7, 8, 4, 9, 9, 0, 4, 0, 9, 9, 7, 8, 8, 5, 9, 0, 0, 5, 9, 9, 7, 8, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 7, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 8, 8, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0199_valid : lpqSparseCertificateCheck lpqOrder10Cert0199 = true := by
  decide +kernel

theorem lpqOrder10Cert0199_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0199 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0199_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0199.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0199 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0199 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0199 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0199 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0199 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0199 lpqOrder10Cert0199_semantic_valid) s

theorem lpqOrder10Cert0199_real_primal_bound (x : Fin lpqOrder10Cert0199.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0199 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0199 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0199 lpqOrder10Cert0199_valid x h

def lpqOrder10Cert0200 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 687,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 4, 4, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 2, 2, 1, 3, 1, 2, 4, 4, 0, 2, 6, 6, 3, 1, 5, 2, 4, 4, 2, 0, 6, 6, 3, 1, 5, 4, 2, 2, 6, 6, 0, 2, 3, 5, 1, 4, 2, 2, 6, 6, 2, 0, 3, 5, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 5, 5, 2, 0, 4, 3, 1, 1, 5, 5, 1, 1, 2, 4, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 1, 7, 1, 7, 8, 8, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 2, 8, 7, 7, 3, 8, 9, 9, 0, 3, 1, 8, 7, 7, 8, 4, 9, 9, 0, 4, 1, 7, 9, 9, 8, 8, 5, 9, 1, 0, 5, 7, 9, 9, 8, 8, 9, 6, 1, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 1, 8, 7, 7, 8, 8, 9, 9, 0, 8, 1, 7, 9, 9, 8, 8, 9, 9, 1, 0, 9],
  demands := [(0, 5), (0, 6), (1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 49, 49, 25],
  dualCuts := [(371, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0200_valid : lpqSparseCertificateCheck lpqOrder10Cert0200 = true := by
  decide +kernel

theorem lpqOrder10Cert0200_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0200 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0200_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0200.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0200 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0200 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0200 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0200 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0200 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0200 lpqOrder10Cert0200_semantic_valid) s

theorem lpqOrder10Cert0200_real_primal_bound (x : Fin lpqOrder10Cert0200.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0200 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0200 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0200 lpqOrder10Cert0200_valid x h

def lpqOrder10Cert0201 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 688,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 2, 2, 1, 3, 1, 2, 4, 4, 0, 2, 4, 4, 3, 1, 3, 2, 4, 4, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 2, 8, 7, 7, 3, 8, 9, 9, 0, 3, 0, 8, 7, 7, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 8, 8, 5, 9, 0, 0, 5, 9, 9, 9, 8, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 7, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 8, 8, 9, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(140, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0201_valid : lpqSparseCertificateCheck lpqOrder10Cert0201 = true := by
  decide +kernel

theorem lpqOrder10Cert0201_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0201 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0201_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0201.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0201 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0201 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0201 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0201 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0201 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0201 lpqOrder10Cert0201_semantic_valid) s

theorem lpqOrder10Cert0201_real_primal_bound (x : Fin lpqOrder10Cert0201.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0201 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0201 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0201 lpqOrder10Cert0201_valid x h

def lpqOrder10Cert0202 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 689,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 4, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 4, 4, 3, 1, 3, 4, 2, 4, 2, 4, 0, 2, 3, 3, 1, 4, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 3, 1, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 1, 7, 1, 7, 9, 8, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 1, 8, 9, 7, 3, 8, 9, 9, 0, 3, 3, 8, 7, 7, 8, 4, 9, 9, 0, 4, 3, 7, 9, 7, 9, 8, 5, 9, 1, 3, 5, 7, 9, 7, 9, 8, 9, 6, 1, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 1, 8, 7, 7, 8, 8, 9, 9, 0, 8, 3, 7, 9, 7, 9, 8, 9, 9, 1, 3, 9],
  demands := [(0, 5), (0, 6), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (309, ((25 : ℚ) / (2 : ℚ))), (445, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0202_valid : lpqSparseCertificateCheck lpqOrder10Cert0202 = true := by
  decide +kernel

theorem lpqOrder10Cert0202_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0202 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0202_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0202.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0202 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0202 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0202 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0202 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0202 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0202 lpqOrder10Cert0202_semantic_valid) s

theorem lpqOrder10Cert0202_real_primal_bound (x : Fin lpqOrder10Cert0202.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0202 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0202 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0202 lpqOrder10Cert0202_valid x h

def lpqOrder10Cert0203 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 690,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 4, 4, 3, 1, 3, 2, 2, 4, 2, 4, 0, 2, 3, 3, 1, 2, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 9, 8, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 0, 8, 9, 7, 3, 8, 9, 9, 0, 3, 3, 8, 7, 7, 8, 4, 9, 9, 0, 4, 0, 9, 9, 7, 9, 8, 5, 9, 0, 0, 5, 9, 9, 7, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 7, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (10, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0203_valid : lpqSparseCertificateCheck lpqOrder10Cert0203 = true := by
  decide +kernel

theorem lpqOrder10Cert0203_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0203 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0203_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0203.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0203 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0203 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0203 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0203 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0203 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0203 lpqOrder10Cert0203_semantic_valid) s

theorem lpqOrder10Cert0203_real_primal_bound (x : Fin lpqOrder10Cert0203.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0203 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0203 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0203 lpqOrder10Cert0203_valid x h

def lpqOrder10Cert0204 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 691,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 4, 2, 2, 1, 3, 1, 2, 2, 0, 2, 4, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 4, 4, 3, 1, 3, 4, 2, 2, 2, 4, 0, 2, 3, 3, 1, 4, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 3, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 1, 7, 1, 7, 9, 8, 9, 9, 1, 0, 1, 7, 7, 2, 9, 8, 9, 9, 2, 0, 2, 8, 9, 9, 3, 8, 9, 9, 0, 3, 3, 8, 7, 7, 8, 4, 9, 9, 0, 4, 3, 7, 9, 9, 9, 8, 5, 9, 1, 3, 5, 7, 9, 9, 9, 8, 9, 6, 1, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 1, 8, 7, 7, 8, 8, 9, 9, 0, 8, 3, 7, 9, 9, 9, 8, 9, 9, 1, 3, 9],
  demands := [(0, 5), (0, 6), (1, 4), (2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(371, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0204_valid : lpqSparseCertificateCheck lpqOrder10Cert0204 = true := by
  decide +kernel

theorem lpqOrder10Cert0204_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0204 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0204_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0204.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0204 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0204 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0204 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0204 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0204 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0204 lpqOrder10Cert0204_semantic_valid) s

theorem lpqOrder10Cert0204_real_primal_bound (x : Fin lpqOrder10Cert0204.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0204 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0204 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0204 lpqOrder10Cert0204_valid x h

def lpqOrder10Cert0205 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 692,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 2, 2, 1, 3, 1, 2, 2, 0, 2, 4, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 9, 8, 9, 9, 1, 0, 1, 7, 7, 2, 9, 8, 9, 9, 2, 0, 2, 8, 9, 9, 3, 8, 9, 9, 0, 3, 3, 8, 7, 7, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 9, 8, 5, 9, 0, 0, 5, 9, 9, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 7, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 4), (2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0205_valid : lpqSparseCertificateCheck lpqOrder10Cert0205 = true := by
  decide +kernel

theorem lpqOrder10Cert0205_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0205 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0205_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0205.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0205 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0205 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0205 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0205 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0205 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0205 lpqOrder10Cert0205_semantic_valid) s

theorem lpqOrder10Cert0205_real_primal_bound (x : Fin lpqOrder10Cert0205.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0205 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0205 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0205 lpqOrder10Cert0205_valid x h

def lpqOrder10Cert0206 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 693,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 2, 2, 2, 2, 0, 2, 3, 3, 1, 4, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 3, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 1, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 9, 9, 3, 8, 9, 9, 0, 3, 3, 8, 9, 9, 8, 4, 9, 9, 0, 4, 4, 7, 9, 9, 9, 9, 5, 9, 1, 3, 5, 7, 9, 9, 9, 9, 9, 6, 1, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 1, 8, 7, 7, 8, 8, 9, 9, 0, 8, 3, 7, 9, 9, 9, 9, 9, 9, 1, 3, 9],
  demands := [(0, 5), (0, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0206_valid : lpqSparseCertificateCheck lpqOrder10Cert0206 = true := by
  decide +kernel

theorem lpqOrder10Cert0206_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0206 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0206_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0206.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0206 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0206 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0206 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0206 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0206 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0206 lpqOrder10Cert0206_semantic_valid) s

theorem lpqOrder10Cert0206_real_primal_bound (x : Fin lpqOrder10Cert0206.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0206 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0206 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0206 lpqOrder10Cert0206_valid x h

def lpqOrder10Cert0207 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 694,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 9, 9, 9, 9, 1, 0, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 9, 9, 3, 8, 9, 9, 0, 3, 3, 8, 9, 9, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 7, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0207_valid : lpqSparseCertificateCheck lpqOrder10Cert0207 = true := by
  decide +kernel

theorem lpqOrder10Cert0207_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0207 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0207_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0207.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0207 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0207 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0207 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0207 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0207 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0207 lpqOrder10Cert0207_semantic_valid) s

theorem lpqOrder10Cert0207_real_primal_bound (x : Fin lpqOrder10Cert0207.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0207 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0207 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0207 lpqOrder10Cert0207_valid x h

def lpqOrder10Cert0208 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 698,
  edges := [(0, 7), (1, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9), (7, 8), (7, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 3, 1, 2, 2, 2, 0, 3, 3, 3, 3, 3, 1, 2, 2, 3, 3, 0, 2, 2, 2, 2, 2, 1, 1, 3, 3, 2, 0, 2, 4, 4, 2, 1, 3, 3, 3, 2, 2, 0, 4, 4, 2, 1, 3, 3, 3, 2, 4, 4, 0, 2, 2, 3, 1, 3, 3, 2, 4, 4, 2, 0, 2, 3, 1, 1, 1, 2, 2, 2, 2, 2, 0, 1, 1, 2, 2, 1, 1, 1, 3, 3, 1, 0, 2, 2, 2, 1, 3, 3, 1, 1, 1, 2, 0],
  parents := [0, 7, 8, 8, 8, 9, 9, 0, 7, 7, 7, 1, 8, 8, 8, 9, 9, 1, 7, 7, 7, 7, 2, 8, 8, 9, 9, 8, 2, 2, 7, 7, 8, 3, 8, 9, 9, 8, 3, 2, 7, 7, 8, 8, 4, 9, 9, 8, 4, 2, 7, 7, 9, 8, 8, 5, 9, 9, 2, 5, 7, 7, 9, 8, 8, 9, 6, 9, 2, 6, 7, 7, 8, 8, 8, 9, 9, 7, 7, 7, 7, 7, 8, 8, 8, 9, 9, 8, 8, 2, 7, 7, 9, 8, 8, 9, 9, 9, 2, 9],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0208_valid : lpqSparseCertificateCheck lpqOrder10Cert0208 = true := by
  decide +kernel

theorem lpqOrder10Cert0208_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0208 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0208_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0208.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0208 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0208 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0208 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0208 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0208 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0208 lpqOrder10Cert0208_semantic_valid) s

theorem lpqOrder10Cert0208_real_primal_bound (x : Fin lpqOrder10Cert0208.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0208 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0208 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0208 lpqOrder10Cert0208_valid x h

def lpqOrder10Cert0209 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 710,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 4, 4, 3, 1, 3, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 2, 2, 4, 4, 4, 0, 2, 3, 3, 1, 2, 2, 4, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 0, 8, 8, 7, 3, 8, 9, 9, 0, 3, 0, 8, 8, 7, 8, 4, 9, 9, 0, 4, 0, 9, 9, 7, 8, 8, 5, 9, 0, 0, 5, 9, 9, 7, 8, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 8, 8, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (12, ((25 : ℚ) / (2 : ℚ))), (48, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0209_valid : lpqSparseCertificateCheck lpqOrder10Cert0209 = true := by
  decide +kernel

theorem lpqOrder10Cert0209_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0209 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0209_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0209.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0209 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0209 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0209 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0209 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0209 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0209 lpqOrder10Cert0209_semantic_valid) s

theorem lpqOrder10Cert0209_real_primal_bound (x : Fin lpqOrder10Cert0209.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0209 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0209 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0209 lpqOrder10Cert0209_valid x h

def lpqOrder10Cert0210 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 711,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 4, 4, 2, 2, 1, 3, 1, 2, 2, 4, 0, 2, 4, 4, 3, 1, 3, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 2, 4, 2, 4, 4, 0, 2, 3, 3, 1, 2, 4, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 3, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 0, 7, 7, 2, 8, 8, 9, 9, 2, 0, 2, 8, 8, 7, 3, 8, 9, 9, 0, 3, 0, 8, 8, 7, 8, 4, 9, 9, 0, 4, 0, 9, 7, 9, 8, 8, 5, 9, 0, 0, 5, 9, 7, 9, 8, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 7, 9, 8, 8, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(141, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0210_valid : lpqSparseCertificateCheck lpqOrder10Cert0210 = true := by
  decide +kernel

theorem lpqOrder10Cert0210_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0210 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0210_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0210.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0210 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0210 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0210 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0210 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0210 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0210 lpqOrder10Cert0210_semantic_valid) s

theorem lpqOrder10Cert0210_real_primal_bound (x : Fin lpqOrder10Cert0210.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0210 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0210 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0210 lpqOrder10Cert0210_valid x h

def lpqOrder10Cert0211 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 712,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 2, 2, 1, 3, 1, 2, 2, 4, 0, 2, 4, 4, 3, 1, 3, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 2, 8, 8, 7, 3, 8, 9, 9, 0, 3, 0, 8, 8, 7, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 8, 8, 5, 9, 0, 0, 5, 9, 9, 9, 8, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 8, 8, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0211_valid : lpqSparseCertificateCheck lpqOrder10Cert0211 = true := by
  decide +kernel

theorem lpqOrder10Cert0211_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0211 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0211_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0211.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0211 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0211 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0211 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0211 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0211 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0211 lpqOrder10Cert0211_semantic_valid) s

theorem lpqOrder10Cert0211_real_primal_bound (x : Fin lpqOrder10Cert0211.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0211 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0211 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0211 lpqOrder10Cert0211_valid x h

def lpqOrder10Cert0212 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 713,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 2, 2, 4, 2, 4, 0, 2, 3, 3, 1, 2, 2, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 0, 8, 8, 7, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 0, 9, 9, 7, 9, 8, 5, 9, 0, 0, 5, 9, 9, 7, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 9, 8, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (10, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0212_valid : lpqSparseCertificateCheck lpqOrder10Cert0212 = true := by
  decide +kernel

theorem lpqOrder10Cert0212_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0212 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0212_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0212.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0212 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0212 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0212 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0212 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0212 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0212 lpqOrder10Cert0212_semantic_valid) s

theorem lpqOrder10Cert0212_real_primal_bound (x : Fin lpqOrder10Cert0212.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0212 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0212 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0212 lpqOrder10Cert0212_valid x h

def lpqOrder10Cert0213 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 714,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 4, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 2, 4, 2, 2, 4, 0, 2, 3, 3, 1, 2, 4, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 3, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 0, 7, 7, 2, 9, 8, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 0, 9, 7, 9, 9, 8, 5, 9, 0, 0, 5, 9, 7, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 7, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0213_valid : lpqSparseCertificateCheck lpqOrder10Cert0213 = true := by
  decide +kernel

theorem lpqOrder10Cert0213_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0213 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0213_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0213.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0213 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0213 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0213 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0213 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0213 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0213 lpqOrder10Cert0213_semantic_valid) s

theorem lpqOrder10Cert0213_real_primal_bound (x : Fin lpqOrder10Cert0213.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0213 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0213 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0213 lpqOrder10Cert0213_valid x h

def lpqOrder10Cert0214 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 715,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 4, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 9, 8, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 9, 8, 5, 9, 0, 0, 5, 9, 9, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0214_valid : lpqSparseCertificateCheck lpqOrder10Cert0214 = true := by
  decide +kernel

theorem lpqOrder10Cert0214_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0214 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0214_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0214.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0214 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0214 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0214 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0214 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0214 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0214 lpqOrder10Cert0214_semantic_valid) s

theorem lpqOrder10Cert0214_real_primal_bound (x : Fin lpqOrder10Cert0214.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0214 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0214 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0214 lpqOrder10Cert0214_valid x h

def lpqOrder10Cert0215 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 716,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 2, 3, 3, 1, 2, 4, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 3, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 0, 7, 7, 2, 8, 8, 9, 9, 2, 0, 0, 8, 8, 7, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 4, 9, 7, 7, 9, 9, 5, 9, 0, 0, 5, 9, 7, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 7, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0215_valid : lpqSparseCertificateCheck lpqOrder10Cert0215 = true := by
  decide +kernel

theorem lpqOrder10Cert0215_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0215 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0215_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0215.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0215 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0215 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0215 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0215 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0215 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0215 lpqOrder10Cert0215_semantic_valid) s

theorem lpqOrder10Cert0215_real_primal_bound (x : Fin lpqOrder10Cert0215.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0215 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0215 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0215 lpqOrder10Cert0215_valid x h

def lpqOrder10Cert0216 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 717,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 3, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 0, 8, 8, 7, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 4, 9, 9, 7, 9, 9, 5, 9, 0, 0, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (2, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0216_valid : lpqSparseCertificateCheck lpqOrder10Cert0216 = true := by
  decide +kernel

theorem lpqOrder10Cert0216_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0216 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0216_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0216.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0216 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0216 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0216 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0216 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0216 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0216 lpqOrder10Cert0216_semantic_valid) s

theorem lpqOrder10Cert0216_real_primal_bound (x : Fin lpqOrder10Cert0216.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0216 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0216 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0216 lpqOrder10Cert0216_valid x h

def lpqOrder10Cert0217 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 718,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 4, 2, 2, 2, 0, 2, 3, 3, 1, 4, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 3, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 2, 7, 1, 7, 8, 8, 9, 9, 1, 1, 2, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 9, 9, 0, 3, 3, 8, 8, 9, 8, 4, 9, 9, 0, 4, 4, 7, 7, 9, 9, 9, 5, 9, 2, 3, 5, 7, 7, 9, 9, 9, 9, 6, 2, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 2, 8, 8, 7, 8, 8, 9, 9, 0, 8, 3, 7, 7, 9, 9, 9, 9, 9, 2, 3, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0217_valid : lpqSparseCertificateCheck lpqOrder10Cert0217 = true := by
  decide +kernel

theorem lpqOrder10Cert0217_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0217 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0217_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0217.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0217 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0217 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0217 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0217 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0217 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0217 lpqOrder10Cert0217_semantic_valid) s

theorem lpqOrder10Cert0217_real_primal_bound (x : Fin lpqOrder10Cert0217.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0217 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0217 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0217 lpqOrder10Cert0217_valid x h

def lpqOrder10Cert0218 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 719,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 2, 2, 2, 0, 2, 3, 3, 1, 2, 4, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 3, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 0, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 9, 9, 0, 3, 3, 8, 8, 9, 8, 4, 9, 9, 0, 4, 4, 9, 7, 9, 9, 9, 5, 9, 0, 0, 5, 9, 7, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 7, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0218_valid : lpqSparseCertificateCheck lpqOrder10Cert0218 = true := by
  decide +kernel

theorem lpqOrder10Cert0218_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0218 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0218_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0218.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0218 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0218 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0218 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0218 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0218 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0218 lpqOrder10Cert0218_semantic_valid) s

theorem lpqOrder10Cert0218_real_primal_bound (x : Fin lpqOrder10Cert0218.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0218 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0218 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0218 lpqOrder10Cert0218_valid x h

def lpqOrder10Cert0219 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 720,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 9, 9, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 9, 9, 0, 3, 3, 8, 8, 9, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0219_valid : lpqSparseCertificateCheck lpqOrder10Cert0219 = true := by
  decide +kernel

theorem lpqOrder10Cert0219_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0219 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0219_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0219.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0219 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0219 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0219 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0219 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0219 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0219 lpqOrder10Cert0219_semantic_valid) s

theorem lpqOrder10Cert0219_real_primal_bound (x : Fin lpqOrder10Cert0219.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0219 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0219 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0219 lpqOrder10Cert0219_valid x h

def lpqOrder10Cert0220 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 727,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 4, 4, 3, 1, 3, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 4, 4, 0, 2, 3, 3, 1, 2, 2, 2, 4, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 3, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 0, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 8, 8, 5, 9, 0, 0, 5, 9, 9, 9, 8, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 8, 8, 9, 9, 0, 0, 9],
  demands := [(3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(12, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0220_valid : lpqSparseCertificateCheck lpqOrder10Cert0220 = true := by
  decide +kernel

theorem lpqOrder10Cert0220_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0220 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0220_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0220.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0220 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0220 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0220 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0220 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0220 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0220 lpqOrder10Cert0220_semantic_valid) s

theorem lpqOrder10Cert0220_real_primal_bound (x : Fin lpqOrder10Cert0220.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0220 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0220 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0220 lpqOrder10Cert0220_valid x h

def lpqOrder10Cert0221 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 728,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 2, 2, 2, 4, 0, 2, 3, 3, 1, 2, 2, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 9, 9, 9, 8, 5, 9, 0, 0, 5, 9, 9, 9, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 8, 9, 9, 0, 0, 9],
  demands := [(4, 5), (4, 6)],
  weights := [25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0221_valid : lpqSparseCertificateCheck lpqOrder10Cert0221 = true := by
  decide +kernel

theorem lpqOrder10Cert0221_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0221 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0221_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0221.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0221 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0221 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0221 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0221 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0221 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0221 lpqOrder10Cert0221_semantic_valid) s

theorem lpqOrder10Cert0221_real_primal_bound (x : Fin lpqOrder10Cert0221.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0221 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0221 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0221 lpqOrder10Cert0221_valid x h

def lpqOrder10Cert0222 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 729,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 4, 2, 2, 0, 2, 3, 3, 1, 2, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 3, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 2, 0, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 7, 9, 9, 5, 9, 0, 0, 5, 9, 9, 7, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 7, 9, 9, 9, 9, 0, 0, 9],
  demands := [(2, 5), (2, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0222_valid : lpqSparseCertificateCheck lpqOrder10Cert0222 = true := by
  decide +kernel

theorem lpqOrder10Cert0222_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0222 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0222_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0222.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0222 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0222 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0222 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0222 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0222 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0222 lpqOrder10Cert0222_semantic_valid) s

theorem lpqOrder10Cert0222_real_primal_bound (x : Fin lpqOrder10Cert0222.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0222 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0222 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0222 lpqOrder10Cert0222_valid x h

def lpqOrder10Cert0223 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 730,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 3, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 1, 7, 7, 2, 8, 8, 9, 9, 2, 2, 2, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 4, 9, 9, 9, 9, 9, 5, 9, 0, 0, 5, 9, 9, 9, 9, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0223_valid : lpqSparseCertificateCheck lpqOrder10Cert0223 = true := by
  decide +kernel

theorem lpqOrder10Cert0223_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0223 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0223_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0223.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0223 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0223 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0223 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0223 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0223 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0223 lpqOrder10Cert0223_semantic_valid) s

theorem lpqOrder10Cert0223_real_primal_bound (x : Fin lpqOrder10Cert0223.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0223 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0223 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0223 lpqOrder10Cert0223_valid x h

def lpqOrder10Cert0224 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 737,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 4, 4, 2, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 4, 4, 0, 2, 6, 6, 3, 1, 5, 2, 4, 4, 2, 0, 6, 6, 3, 1, 5, 4, 2, 4, 6, 6, 0, 2, 3, 5, 1, 4, 2, 4, 6, 6, 2, 0, 3, 5, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 5, 5, 2, 0, 4, 3, 1, 3, 5, 5, 1, 1, 2, 4, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 1, 7, 1, 7, 8, 8, 9, 9, 1, 0, 1, 7, 7, 2, 8, 8, 9, 9, 2, 0, 1, 8, 7, 7, 3, 8, 9, 9, 0, 3, 1, 8, 7, 7, 8, 4, 9, 9, 0, 4, 1, 7, 9, 7, 8, 8, 5, 9, 1, 0, 5, 7, 9, 7, 8, 8, 9, 6, 1, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 1, 8, 7, 7, 8, 8, 9, 9, 0, 8, 1, 7, 9, 7, 8, 8, 9, 9, 1, 0, 9],
  demands := [(0, 5), (0, 6), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 49, 49, 49, 49, 25],
  dualCuts := [(2, ((1 : ℚ) / (2 : ℚ))), (140, ((24 : ℚ) / (1 : ℚ))), (305, ((49 : ℚ) / (2 : ℚ))), (371, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0224_valid : lpqSparseCertificateCheck lpqOrder10Cert0224 = true := by
  decide +kernel

theorem lpqOrder10Cert0224_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0224 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0224_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0224.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0224 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0224 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0224 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0224 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0224 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0224 lpqOrder10Cert0224_semantic_valid) s

theorem lpqOrder10Cert0224_real_primal_bound (x : Fin lpqOrder10Cert0224.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0224 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0224 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0224 lpqOrder10Cert0224_valid x h

def lpqOrder10Cert0225 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 738,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 4, 4, 6, 6, 1, 3, 5, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 4, 4, 6, 2, 4, 0, 2, 5, 3, 1, 4, 4, 6, 2, 4, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 5, 5, 0, 2, 4, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 3, 3, 5, 1, 3, 1, 1, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 3, 7, 1, 7, 8, 8, 9, 9, 1, 1, 3, 7, 7, 2, 8, 8, 9, 9, 2, 0, 3, 8, 8, 7, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 3, 8, 8, 7, 9, 8, 5, 9, 0, 3, 5, 8, 8, 7, 9, 8, 9, 6, 0, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 3, 8, 8, 7, 8, 8, 9, 9, 0, 8, 3, 8, 8, 7, 9, 8, 9, 9, 0, 3, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (308, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0225_valid : lpqSparseCertificateCheck lpqOrder10Cert0225 = true := by
  decide +kernel

theorem lpqOrder10Cert0225_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0225 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0225_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0225.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0225 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0225 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0225 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0225 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0225 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0225 lpqOrder10Cert0225_semantic_valid) s

theorem lpqOrder10Cert0225_real_primal_bound (x : Fin lpqOrder10Cert0225.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0225 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0225 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0225 lpqOrder10Cert0225_valid x h

def lpqOrder10Cert0226 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 739,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 4, 4, 4, 2, 4, 0, 2, 5, 3, 1, 4, 4, 4, 2, 4, 2, 0, 5, 3, 1, 1, 1, 1, 3, 3, 5, 5, 0, 2, 4, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 3, 3, 3, 1, 3, 1, 1, 4, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 3, 7, 1, 7, 8, 8, 9, 9, 1, 1, 3, 7, 7, 2, 8, 8, 9, 9, 2, 2, 3, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 3, 8, 8, 8, 9, 8, 5, 9, 0, 3, 5, 8, 8, 8, 9, 8, 9, 6, 0, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 3, 8, 8, 8, 8, 8, 9, 9, 0, 8, 3, 8, 8, 8, 9, 8, 9, 9, 0, 3, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (4, 5), (4, 6), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(304, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0226_valid : lpqSparseCertificateCheck lpqOrder10Cert0226 = true := by
  decide +kernel

theorem lpqOrder10Cert0226_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0226 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0226_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0226.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0226 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0226 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0226 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0226 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0226 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0226 lpqOrder10Cert0226_semantic_valid) s

theorem lpqOrder10Cert0226_real_primal_bound (x : Fin lpqOrder10Cert0226.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0226 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0226 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0226 lpqOrder10Cert0226_valid x h

def lpqOrder10Cert0227 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 740,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 2, 1, 3, 1, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 4, 4, 6, 4, 1, 5, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 4, 4, 6, 2, 2, 0, 4, 5, 1, 3, 2, 2, 4, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 3, 3, 5, 1, 1, 1, 3, 4, 0, 2, 1, 1, 3, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 8, 9, 0, 3, 0, 7, 1, 7, 9, 9, 8, 9, 1, 3, 1, 7, 7, 2, 9, 9, 8, 9, 2, 3, 0, 9, 9, 7, 3, 8, 8, 9, 0, 3, 3, 9, 9, 7, 8, 4, 8, 9, 0, 4, 4, 9, 9, 7, 8, 8, 5, 9, 0, 5, 3, 9, 9, 7, 9, 9, 8, 6, 0, 3, 6, 7, 7, 7, 9, 9, 8, 9, 7, 3, 0, 9, 9, 7, 8, 8, 8, 9, 0, 8, 3, 9, 9, 7, 9, 9, 8, 9, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(2, ((24 : ℚ) / (1 : ℚ))), (16, ((24 : ℚ) / (1 : ℚ))), (32, ((1 : ℚ) / (2 : ℚ))), (156, ((1 : ℚ) / (2 : ℚ))), (444, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [(7, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((149 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0227_valid : lpqSparseCertificateCheck lpqOrder10Cert0227 = true := by
  decide +kernel

theorem lpqOrder10Cert0227_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0227 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0227_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0227.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0227 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0227 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0227 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0227 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0227 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0227 lpqOrder10Cert0227_semantic_valid) s

theorem lpqOrder10Cert0227_real_primal_bound (x : Fin lpqOrder10Cert0227.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0227 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0227 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0227 lpqOrder10Cert0227_valid x h

def lpqOrder10Cert0228 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 741,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 2, 1, 3, 1, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 4, 4, 4, 2, 2, 0, 4, 5, 1, 3, 2, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 3, 3, 3, 1, 1, 1, 3, 4, 0, 2, 1, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 8, 9, 0, 3, 0, 7, 1, 7, 9, 9, 8, 9, 1, 3, 1, 7, 7, 2, 9, 9, 8, 9, 2, 3, 2, 9, 9, 9, 3, 8, 8, 9, 0, 3, 3, 9, 9, 9, 8, 4, 8, 9, 0, 4, 4, 9, 9, 9, 8, 8, 5, 9, 0, 5, 3, 9, 9, 9, 9, 9, 8, 6, 0, 3, 6, 7, 7, 7, 9, 9, 8, 9, 7, 3, 0, 9, 9, 9, 8, 8, 8, 9, 0, 8, 3, 9, 9, 9, 9, 9, 8, 9, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (5, 6), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0228_valid : lpqSparseCertificateCheck lpqOrder10Cert0228 = true := by
  decide +kernel

theorem lpqOrder10Cert0228_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0228 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0228_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0228.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0228 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0228 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0228 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0228 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0228 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0228 lpqOrder10Cert0228_semantic_valid) s

theorem lpqOrder10Cert0228_real_primal_bound (x : Fin lpqOrder10Cert0228.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0228 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0228 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0228 lpqOrder10Cert0228_valid x h

def lpqOrder10Cert0229 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 742,
  edges := [(0, 7), (0, 9), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 3, 1, 2, 0, 2, 2, 2, 2, 2, 1, 3, 1, 2, 2, 0, 2, 2, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 2, 2, 2, 2, 0, 2, 3, 1, 1, 2, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 3, 3, 3, 1, 1, 1, 3, 4, 0, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 9, 9, 0, 3, 0, 7, 1, 7, 9, 9, 9, 9, 1, 3, 1, 7, 7, 2, 9, 9, 9, 9, 2, 3, 2, 9, 9, 9, 3, 8, 8, 9, 0, 3, 3, 9, 9, 9, 8, 4, 8, 9, 0, 4, 4, 9, 9, 9, 8, 8, 5, 9, 0, 5, 5, 9, 9, 9, 9, 9, 9, 6, 0, 3, 6, 7, 7, 7, 9, 9, 9, 9, 7, 3, 0, 9, 9, 9, 8, 8, 8, 9, 0, 8, 3, 9, 9, 9, 9, 9, 9, 9, 0, 3, 9],
  demands := [(7, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0229_valid : lpqSparseCertificateCheck lpqOrder10Cert0229 = true := by
  decide +kernel

theorem lpqOrder10Cert0229_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0229 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0229_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0229.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0229 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0229 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0229 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0229 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0229 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0229 lpqOrder10Cert0229_semantic_valid) s

theorem lpqOrder10Cert0229_real_primal_bound (x : Fin lpqOrder10Cert0229.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0229 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0229 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0229 lpqOrder10Cert0229_valid x h

def lpqOrder10Cert0230 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 744,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 3, 1, 3, 2, 2, 2, 4, 0, 5, 5, 5, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 3, 3, 5, 2, 0, 2, 2, 4, 1, 3, 3, 3, 5, 2, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 4, 4, 4, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 7, 7, 1, 7, 8, 9, 9, 9, 1, 1, 7, 7, 7, 2, 8, 9, 9, 9, 2, 0, 7, 8, 8, 7, 3, 9, 9, 9, 0, 3, 7, 7, 7, 7, 8, 4, 9, 9, 9, 0, 4, 7, 7, 7, 8, 9, 5, 9, 9, 0, 5, 7, 7, 7, 8, 9, 9, 6, 9, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 7, 8, 8, 7, 8, 9, 9, 9, 0, 8, 7, 7, 7, 7, 8, 9, 9, 9, 9, 0, 9],
  demands := [(2, 3), (3, 9), (4, 8), (5, 8), (6, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0230_valid : lpqSparseCertificateCheck lpqOrder10Cert0230 = true := by
  decide +kernel

theorem lpqOrder10Cert0230_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0230 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0230_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0230.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0230 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0230 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0230 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0230 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0230 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0230 lpqOrder10Cert0230_semantic_valid) s

theorem lpqOrder10Cert0230_real_primal_bound (x : Fin lpqOrder10Cert0230.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0230 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0230 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0230 lpqOrder10Cert0230_valid x h

def lpqOrder10Cert0231 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 745,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 3, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 3, 3, 3, 3, 2, 0, 2, 4, 2, 1, 3, 3, 3, 3, 2, 2, 0, 4, 2, 1, 1, 1, 1, 3, 4, 4, 4, 0, 2, 3, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 8, 7, 1, 7, 8, 9, 9, 9, 1, 1, 8, 7, 7, 2, 8, 9, 9, 9, 2, 2, 8, 8, 8, 8, 3, 9, 9, 9, 0, 3, 8, 8, 8, 8, 8, 4, 9, 9, 0, 9, 4, 8, 8, 8, 8, 9, 5, 9, 0, 9, 5, 8, 8, 8, 8, 9, 9, 6, 0, 9, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 8, 8, 8, 8, 8, 9, 9, 9, 0, 8, 8, 8, 8, 8, 8, 9, 9, 9, 0, 9, 9],
  demands := [(4, 7), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0231_valid : lpqSparseCertificateCheck lpqOrder10Cert0231 = true := by
  decide +kernel

theorem lpqOrder10Cert0231_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0231 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0231_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0231.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0231 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0231 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0231 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0231 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0231 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0231 lpqOrder10Cert0231_semantic_valid) s

theorem lpqOrder10Cert0231_real_primal_bound (x : Fin lpqOrder10Cert0231.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0231 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0231 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0231 lpqOrder10Cert0231_valid x h

def lpqOrder10Cert0232 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 755,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 4, 4, 4, 1, 1, 3, 2, 2, 0, 2, 4, 4, 4, 1, 1, 3, 2, 2, 2, 0, 4, 4, 4, 3, 1, 3, 2, 4, 4, 4, 0, 2, 2, 3, 3, 1, 2, 4, 4, 4, 2, 0, 2, 3, 3, 1, 2, 4, 4, 4, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 3, 3, 3, 2, 0, 2, 1, 3, 3, 3, 1, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 9, 9, 0, 0, 0, 7, 1, 7, 8, 9, 9, 9, 1, 1, 0, 7, 7, 2, 8, 9, 9, 9, 2, 2, 0, 8, 8, 8, 3, 9, 9, 9, 0, 3, 0, 9, 7, 7, 8, 4, 9, 9, 0, 0, 4, 9, 7, 7, 8, 9, 5, 9, 0, 0, 5, 9, 7, 7, 8, 9, 9, 6, 0, 0, 6, 7, 7, 7, 8, 9, 9, 9, 7, 0, 0, 8, 8, 8, 8, 9, 9, 9, 0, 8, 0, 9, 7, 7, 8, 9, 9, 9, 0, 0, 9],
  demands := [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(312, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0232_valid : lpqSparseCertificateCheck lpqOrder10Cert0232 = true := by
  decide +kernel

theorem lpqOrder10Cert0232_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0232 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0232_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0232.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0232 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0232 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0232 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0232 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0232 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0232 lpqOrder10Cert0232_semantic_valid) s

theorem lpqOrder10Cert0232_real_primal_bound (x : Fin lpqOrder10Cert0232.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0232 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0232 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0232 lpqOrder10Cert0232_valid x h

def lpqOrder10Cert0233 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 756,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 2, 4, 4, 2, 4, 0, 2, 3, 3, 1, 2, 4, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 1, 3, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 0, 7, 7, 2, 8, 8, 9, 9, 2, 0, 0, 8, 8, 7, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 0, 9, 7, 7, 9, 8, 5, 9, 0, 0, 5, 9, 7, 7, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 7, 8, 8, 9, 9, 0, 8, 0, 9, 7, 7, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (67, ((25 : ℚ) / (2 : ℚ))), (308, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0233_valid : lpqSparseCertificateCheck lpqOrder10Cert0233 = true := by
  decide +kernel

theorem lpqOrder10Cert0233_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0233 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0233_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0233.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0233 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0233 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0233 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0233 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0233 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0233 lpqOrder10Cert0233_semantic_valid) s

theorem lpqOrder10Cert0233_real_primal_bound (x : Fin lpqOrder10Cert0233.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0233 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0233 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0233 lpqOrder10Cert0233_valid x h

def lpqOrder10Cert0234 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 757,
  edges := [(0, 7), (0, 8), (1, 7), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 4, 2, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 4, 4, 3, 1, 3, 4, 4, 2, 2, 4, 0, 2, 3, 3, 1, 4, 4, 2, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 3, 1, 1, 3, 3, 2, 0, 2, 3, 3, 1, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 2, 7, 1, 7, 8, 8, 9, 9, 1, 1, 2, 7, 7, 2, 9, 8, 9, 9, 2, 0, 2, 8, 8, 9, 3, 8, 9, 9, 0, 3, 3, 8, 8, 7, 8, 4, 9, 9, 0, 4, 3, 7, 7, 9, 9, 8, 5, 9, 2, 3, 5, 7, 7, 9, 9, 8, 9, 6, 2, 3, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 2, 8, 8, 7, 8, 8, 9, 9, 0, 8, 3, 7, 7, 9, 9, 8, 9, 9, 2, 3, 9],
  demands := [(0, 5), (0, 6), (1, 5), (1, 6), (2, 4), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(306, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0234_valid : lpqSparseCertificateCheck lpqOrder10Cert0234 = true := by
  decide +kernel

theorem lpqOrder10Cert0234_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0234 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0234_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0234.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0234 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0234 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0234 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0234 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0234 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0234 lpqOrder10Cert0234_semantic_valid) s

theorem lpqOrder10Cert0234_real_primal_bound (x : Fin lpqOrder10Cert0234.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0234 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0234 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0234 lpqOrder10Cert0234_valid x h

def lpqOrder10Cert0235 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 758,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 4, 1, 1, 3, 2, 2, 0, 2, 2, 4, 4, 1, 1, 3, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 4, 4, 3, 1, 3, 2, 4, 4, 2, 4, 0, 2, 3, 3, 1, 2, 4, 4, 2, 4, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 1, 1, 1, 1, 3, 3, 2, 0, 2, 1, 3, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 9, 9, 0, 0, 0, 7, 1, 7, 8, 8, 9, 9, 1, 1, 0, 7, 7, 2, 8, 8, 9, 9, 2, 2, 0, 8, 8, 8, 3, 8, 9, 9, 0, 3, 3, 8, 8, 8, 8, 4, 9, 9, 0, 4, 0, 9, 7, 7, 9, 8, 5, 9, 0, 0, 5, 9, 7, 7, 9, 8, 9, 6, 0, 0, 6, 7, 7, 7, 8, 8, 9, 9, 7, 0, 0, 8, 8, 8, 8, 8, 9, 9, 0, 8, 0, 9, 7, 7, 9, 8, 9, 9, 0, 0, 9],
  demands := [(1, 5), (1, 6), (2, 5), (2, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(48, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0235_valid : lpqSparseCertificateCheck lpqOrder10Cert0235 = true := by
  decide +kernel

theorem lpqOrder10Cert0235_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0235 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0235_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0235.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0235 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0235 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0235 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0235 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0235 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0235 lpqOrder10Cert0235_semantic_valid) s

theorem lpqOrder10Cert0235_real_primal_bound (x : Fin lpqOrder10Cert0235.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0235 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0235 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0235 lpqOrder10Cert0235_valid x h

def lpqOrder10Cert0236 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 759,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 4, 4, 4, 4, 1, 3, 3, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 4, 4, 0, 2, 2, 2, 3, 1, 1, 2, 4, 4, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 4, 3, 1, 3, 2, 4, 4, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 1, 3, 3, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 8, 8, 8, 9, 1, 0, 0, 7, 7, 2, 8, 8, 8, 9, 2, 0, 0, 8, 7, 7, 3, 8, 8, 9, 0, 3, 3, 8, 7, 7, 8, 4, 8, 9, 0, 4, 4, 8, 7, 7, 8, 8, 5, 9, 0, 5, 0, 9, 7, 7, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 7, 7, 8, 8, 8, 9, 0, 8, 0, 9, 7, 7, 9, 9, 8, 9, 0, 0, 9],
  demands := [(1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(67, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(8, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0236_valid : lpqSparseCertificateCheck lpqOrder10Cert0236 = true := by
  decide +kernel

theorem lpqOrder10Cert0236_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0236 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0236_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0236.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0236 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0236 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0236 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0236 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0236 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0236 lpqOrder10Cert0236_semantic_valid) s

theorem lpqOrder10Cert0236_real_primal_bound (x : Fin lpqOrder10Cert0236.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0236 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0236 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0236 lpqOrder10Cert0236_valid x h

def lpqOrder10Cert0237 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 760,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 4, 3, 1, 3, 4, 2, 4, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 3, 1, 3, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 1, 7, 1, 7, 9, 9, 8, 9, 1, 0, 1, 7, 7, 2, 8, 8, 8, 9, 2, 0, 1, 8, 9, 7, 3, 8, 8, 9, 0, 3, 3, 8, 9, 7, 8, 4, 8, 9, 0, 4, 4, 8, 7, 7, 8, 8, 5, 9, 0, 5, 3, 7, 9, 7, 9, 9, 8, 6, 1, 3, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 1, 8, 7, 7, 8, 8, 8, 9, 0, 8, 3, 7, 9, 7, 9, 9, 8, 9, 1, 3, 9],
  demands := [(0, 6), (1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (4 : ℚ))), (18, ((25 : ℚ) / (4 : ℚ))), (32, ((25 : ℚ) / (4 : ℚ))), (34, ((25 : ℚ) / (4 : ℚ))), (444, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0237_valid : lpqSparseCertificateCheck lpqOrder10Cert0237 = true := by
  decide +kernel

theorem lpqOrder10Cert0237_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0237 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0237_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0237.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0237 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0237 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0237 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0237 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0237 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0237 lpqOrder10Cert0237_semantic_valid) s

theorem lpqOrder10Cert0237_real_primal_bound (x : Fin lpqOrder10Cert0237.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0237 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0237 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0237 lpqOrder10Cert0237_valid x h

def lpqOrder10Cert0238 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 761,
  edges := [(0, 7), (0, 8), (0, 9), (1, 7), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 4, 4, 4, 4, 1, 3, 3, 2, 2, 4, 0, 2, 2, 2, 3, 1, 1, 2, 2, 4, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 4, 3, 1, 3, 2, 2, 4, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 1, 1, 3, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 0, 7, 1, 7, 9, 9, 8, 9, 1, 0, 1, 7, 7, 2, 8, 8, 8, 9, 2, 0, 0, 8, 9, 7, 3, 8, 8, 9, 0, 3, 3, 8, 9, 7, 8, 4, 8, 9, 0, 4, 4, 8, 7, 7, 8, 8, 5, 9, 0, 5, 0, 9, 9, 7, 9, 9, 8, 6, 0, 0, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 0, 8, 7, 7, 8, 8, 8, 9, 0, 8, 0, 9, 9, 7, 9, 9, 8, 9, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0238_valid : lpqSparseCertificateCheck lpqOrder10Cert0238 = true := by
  decide +kernel

theorem lpqOrder10Cert0238_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0238 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0238_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0238.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0238 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0238 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0238 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0238 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0238 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0238 lpqOrder10Cert0238_semantic_valid) s

theorem lpqOrder10Cert0238_real_primal_bound (x : Fin lpqOrder10Cert0238.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0238 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0238 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0238 lpqOrder10Cert0238_valid x h

def lpqOrder10Cert0239 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 762,
  edges := [(0, 7), (0, 8), (1, 7), (1, 9), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 4, 1, 1, 3, 2, 0, 2, 2, 2, 4, 2, 1, 3, 1, 2, 2, 0, 2, 2, 4, 2, 1, 3, 1, 2, 2, 2, 0, 2, 2, 2, 3, 1, 1, 2, 2, 2, 2, 0, 2, 2, 3, 1, 1, 2, 4, 4, 2, 2, 0, 4, 3, 1, 3, 4, 2, 2, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 1, 3, 3, 1, 1, 1, 3, 2, 0, 2, 3, 1, 1, 1, 1, 3, 1, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 8, 9, 0, 0, 1, 7, 1, 7, 9, 9, 8, 9, 1, 0, 1, 7, 7, 2, 9, 9, 8, 9, 2, 0, 2, 8, 9, 9, 3, 8, 8, 9, 0, 3, 3, 8, 9, 9, 8, 4, 8, 9, 0, 4, 4, 8, 7, 7, 8, 8, 5, 9, 0, 5, 3, 7, 9, 9, 9, 9, 8, 6, 1, 3, 6, 7, 7, 7, 8, 8, 8, 9, 7, 0, 1, 8, 7, 7, 8, 8, 8, 9, 0, 8, 3, 7, 9, 9, 9, 9, 8, 9, 1, 3, 9],
  demands := [(0, 6), (1, 5), (2, 5), (5, 6)],
  weights := [25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ))), (32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0239_valid : lpqSparseCertificateCheck lpqOrder10Cert0239 = true := by
  decide +kernel

theorem lpqOrder10Cert0239_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0239 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0239_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0239.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0239 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0239 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0239 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0239 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0239 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0239 lpqOrder10Cert0239_semantic_valid) s

theorem lpqOrder10Cert0239_real_primal_bound (x : Fin lpqOrder10Cert0239.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0239 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0239 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0239 lpqOrder10Cert0239_valid x h

end Erdos23
