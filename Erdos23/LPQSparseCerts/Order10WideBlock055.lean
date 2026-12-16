module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2640 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7321,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 3, 1, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 6, 6, 3, 1, 5, 1, 2, 4, 2, 0, 6, 6, 3, 1, 5, 1, 4, 2, 6, 6, 0, 2, 3, 5, 1, 5, 4, 2, 6, 6, 2, 0, 3, 5, 1, 5, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 5, 5, 2, 0, 4, 2, 3, 1, 5, 5, 1, 1, 2, 4, 0, 4, 1, 3, 1, 1, 5, 5, 2, 2, 4, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 1, 0, 6, 1, 7, 7, 8, 8, 1, 0, 1, 0, 7, 6, 2, 7, 8, 8, 0, 2, 1, 2, 7, 6, 7, 3, 8, 8, 0, 3, 1, 3, 6, 8, 7, 7, 4, 8, 1, 0, 4, 0, 6, 8, 7, 7, 8, 5, 1, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 1, 0, 7, 6, 7, 7, 8, 8, 0, 7, 1, 0, 6, 8, 7, 7, 8, 8, 1, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 1, 9],
  demands := [(0, 4), (0, 5), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 49, 25, 25],
  dualCuts := [(153, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2640_valid : lpqSparseCertificateCheck lpqOrder10Cert2640 = true := by
  decide +kernel

theorem lpqOrder10Cert2640_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2640 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2640_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2640.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2640 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2640 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2640 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2640 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2640 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2640 lpqOrder10Cert2640_semantic_valid) s

theorem lpqOrder10Cert2640_real_primal_bound (x : Fin lpqOrder10Cert2640.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2640 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2640 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2640 lpqOrder10Cert2640_valid x h

def lpqOrder10Cert2641 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7326,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 4, 4, 3, 1, 3, 1, 2, 4, 2, 0, 4, 4, 3, 1, 3, 1, 2, 2, 4, 4, 0, 2, 3, 3, 1, 3, 2, 2, 4, 4, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 1, 1, 3, 3, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 3, 3, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 8, 0, 0, 0, 0, 6, 1, 7, 7, 8, 8, 1, 0, 1, 0, 7, 6, 2, 7, 8, 8, 0, 2, 0, 2, 7, 6, 7, 3, 8, 8, 0, 3, 0, 3, 8, 8, 7, 7, 4, 8, 0, 0, 4, 0, 8, 8, 7, 7, 8, 5, 0, 0, 5, 0, 6, 6, 7, 7, 8, 8, 6, 0, 0, 0, 7, 6, 7, 7, 8, 8, 0, 7, 0, 0, 8, 8, 7, 7, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 8, 8, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(153, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2641_valid : lpqSparseCertificateCheck lpqOrder10Cert2641 = true := by
  decide +kernel

theorem lpqOrder10Cert2641_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2641 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2641_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2641.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2641 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2641 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2641 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2641 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2641 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2641 lpqOrder10Cert2641_semantic_valid) s

theorem lpqOrder10Cert2641_real_primal_bound (x : Fin lpqOrder10Cert2641.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2641 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2641 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2641 lpqOrder10Cert2641_valid x h

def lpqOrder10Cert2642 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7327,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 8, 8, 0, 1, 1, 1, 2, 9, 6, 2, 9, 9, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 1, 3, 3, 8, 8, 9, 8, 4, 0, 1, 1, 4, 4, 5, 8, 9, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 8, 8, 0, 6, 1, 1, 2, 8, 7, 7, 8, 8, 0, 1, 7, 1, 2, 8, 8, 9, 8, 8, 0, 1, 1, 8, 0, 9, 8, 9, 9, 9, 0, 2, 2, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2642_valid : lpqSparseCertificateCheck lpqOrder10Cert2642 = true := by
  decide +kernel

theorem lpqOrder10Cert2642_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2642 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2642_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2642.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2642 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2642 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2642 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2642 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2642 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2642 lpqOrder10Cert2642_semantic_valid) s

theorem lpqOrder10Cert2642_real_primal_bound (x : Fin lpqOrder10Cert2642.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2642 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2642 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2642 lpqOrder10Cert2642_valid x h

def lpqOrder10Cert2643 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7328,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 9, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 8, 8, 0, 1, 1, 1, 1, 9, 6, 2, 9, 9, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 1, 3, 3, 8, 8, 9, 8, 4, 0, 1, 1, 4, 4, 5, 8, 9, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 8, 8, 0, 6, 1, 1, 1, 8, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 9, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2643_valid : lpqSparseCertificateCheck lpqOrder10Cert2643 = true := by
  decide +kernel

theorem lpqOrder10Cert2643_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2643 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2643_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2643.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2643 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2643 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2643 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2643 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2643 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2643 lpqOrder10Cert2643_semantic_valid) s

theorem lpqOrder10Cert2643_real_primal_bound (x : Fin lpqOrder10Cert2643.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2643 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2643 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2643 lpqOrder10Cert2643_valid x h

def lpqOrder10Cert2644 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7337,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 4, 2, 0, 4, 4, 5, 3, 1, 3, 3, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 0, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 6, 7, 2, 8, 8, 0, 1, 2, 1, 1, 8, 8, 7, 3, 8, 0, 0, 1, 3, 3, 8, 8, 7, 8, 4, 0, 0, 1, 4, 4, 5, 6, 7, 8, 8, 5, 0, 1, 0, 0, 6, 6, 7, 8, 8, 0, 6, 1, 0, 0, 6, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 7, 8, 8, 0, 0, 1, 8, 0, 9, 9, 7, 9, 9, 0, 0, 1, 0, 9],
  demands := [(0, 2), (2, 3), (2, 4), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2644_valid : lpqSparseCertificateCheck lpqOrder10Cert2644 = true := by
  decide +kernel

theorem lpqOrder10Cert2644_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2644 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2644_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2644.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2644 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2644 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2644 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2644 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2644 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2644 lpqOrder10Cert2644_semantic_valid) s

theorem lpqOrder10Cert2644_real_primal_bound (x : Fin lpqOrder10Cert2644.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2644 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2644 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2644 lpqOrder10Cert2644_valid x h

def lpqOrder10Cert2645 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7339,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 8, 8, 0, 1, 1, 1, 1, 9, 6, 2, 8, 8, 0, 2, 2, 2, 2, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 8, 8, 0, 6, 1, 1, 1, 9, 7, 7, 8, 8, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2645_valid : lpqSparseCertificateCheck lpqOrder10Cert2645 = true := by
  decide +kernel

theorem lpqOrder10Cert2645_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2645 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2645_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2645.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2645 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2645 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2645 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2645 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2645 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2645 lpqOrder10Cert2645_semantic_valid) s

theorem lpqOrder10Cert2645_real_primal_bound (x : Fin lpqOrder10Cert2645.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2645 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2645 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2645 lpqOrder10Cert2645_valid x h

def lpqOrder10Cert2646 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7344,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 8, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 1, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 8, 8, 0, 6, 1, 1, 1, 8, 7, 7, 8, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2646_valid : lpqSparseCertificateCheck lpqOrder10Cert2646 = true := by
  decide +kernel

theorem lpqOrder10Cert2646_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2646 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2646_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2646.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2646 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2646 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2646 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2646 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2646 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2646 lpqOrder10Cert2646_semantic_valid) s

theorem lpqOrder10Cert2646_real_primal_bound (x : Fin lpqOrder10Cert2646.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2646 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2646 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2646 lpqOrder10Cert2646_valid x h

def lpqOrder10Cert2647 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7349,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 1, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 7, 9, 0, 1, 0, 0, 0, 7, 1, 7, 7, 9, 0, 1, 1, 1, 1, 7, 7, 2, 7, 9, 0, 1, 2, 2, 2, 7, 7, 7, 3, 9, 0, 1, 3, 3, 0, 9, 9, 9, 7, 4, 0, 1, 0, 0, 4, 5, 7, 7, 7, 9, 5, 1, 0, 0, 0, 7, 6, 7, 7, 9, 0, 6, 1, 1, 1, 7, 7, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2647_valid : lpqSparseCertificateCheck lpqOrder10Cert2647 = true := by
  decide +kernel

theorem lpqOrder10Cert2647_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2647 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2647_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2647.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2647 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2647 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2647 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2647 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2647 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2647 lpqOrder10Cert2647_semantic_valid) s

theorem lpqOrder10Cert2647_real_primal_bound (x : Fin lpqOrder10Cert2647.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2647 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2647 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2647 lpqOrder10Cert2647_valid x h

def lpqOrder10Cert2648 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7350,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 9, 0, 1, 0, 0, 0, 7, 1, 6, 8, 9, 0, 1, 1, 1, 1, 7, 6, 2, 8, 9, 0, 2, 2, 2, 2, 8, 8, 8, 3, 9, 0, 1, 0, 3, 3, 9, 9, 9, 9, 4, 0, 1, 0, 0, 4, 5, 7, 7, 8, 9, 5, 1, 0, 0, 0, 7, 6, 6, 8, 9, 0, 6, 1, 1, 1, 7, 7, 7, 8, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2648_valid : lpqSparseCertificateCheck lpqOrder10Cert2648 = true := by
  decide +kernel

theorem lpqOrder10Cert2648_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2648 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2648_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2648.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2648 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2648 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2648 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2648 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2648 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2648 lpqOrder10Cert2648_semantic_valid) s

theorem lpqOrder10Cert2648_real_primal_bound (x : Fin lpqOrder10Cert2648.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2648 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2648 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2648 lpqOrder10Cert2648_valid x h

def lpqOrder10Cert2649 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7355,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 9, 9, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 9, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 7, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2649_valid : lpqSparseCertificateCheck lpqOrder10Cert2649 = true := by
  decide +kernel

theorem lpqOrder10Cert2649_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2649 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2649_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2649.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2649 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2649 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2649 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2649 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2649 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2649 lpqOrder10Cert2649_semantic_valid) s

theorem lpqOrder10Cert2649_real_primal_bound (x : Fin lpqOrder10Cert2649.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2649 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2649 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2649 lpqOrder10Cert2649_valid x h

def lpqOrder10Cert2650 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7358,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 9, 9, 0, 1, 0, 1, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 2, 2, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 7, 7, 9, 9, 5, 1, 0, 1, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 9, 9, 0, 1, 7, 1, 0, 7, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 0, 1, 9],
  demands := [(5, 6), (5, 8)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2650_valid : lpqSparseCertificateCheck lpqOrder10Cert2650 = true := by
  decide +kernel

theorem lpqOrder10Cert2650_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2650 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2650_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2650.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2650 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2650 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2650 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2650 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2650 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2650 lpqOrder10Cert2650_semantic_valid) s

theorem lpqOrder10Cert2650_real_primal_bound (x : Fin lpqOrder10Cert2650.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2650 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2650 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2650 lpqOrder10Cert2650_valid x h

def lpqOrder10Cert2651 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7362,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 0, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 2, 2, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 4, 5, 7, 7, 8, 8, 5, 1, 0, 0, 0, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 0, 8, 8, 8, 8, 8, 0, 1, 0, 8, 0, 9, 9, 9, 9, 9, 0, 1, 0, 0, 9],
  demands := [(5, 6)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2651_valid : lpqSparseCertificateCheck lpqOrder10Cert2651 = true := by
  decide +kernel

theorem lpqOrder10Cert2651_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2651 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2651_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2651.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2651 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2651 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2651 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2651 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2651 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2651 lpqOrder10Cert2651_semantic_valid) s

theorem lpqOrder10Cert2651_real_primal_bound (x : Fin lpqOrder10Cert2651.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2651 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2651 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2651 lpqOrder10Cert2651_valid x h

def lpqOrder10Cert2652 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7402,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 3, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 7, 7, 1, 6, 8, 8, 8, 1, 1, 6, 6, 7, 6, 2, 8, 8, 8, 2, 2, 6, 6, 5, 6, 6, 3, 8, 8, 8, 9, 3, 3, 5, 6, 6, 8, 4, 8, 8, 9, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 7, 7, 6, 6, 8, 8, 8, 6, 1, 6, 6, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 6, 8, 8, 8, 8, 9, 8, 3, 7, 6, 6, 9, 9, 8, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2652_valid : lpqSparseCertificateCheck lpqOrder10Cert2652 = true := by
  decide +kernel

theorem lpqOrder10Cert2652_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2652 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2652_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2652.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2652 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2652 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2652 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2652 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2652 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2652 lpqOrder10Cert2652_semantic_valid) s

theorem lpqOrder10Cert2652_real_primal_bound (x : Fin lpqOrder10Cert2652.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2652 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2652 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2652 lpqOrder10Cert2652_valid x h

def lpqOrder10Cert2653 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7403,
  edges := [(0, 5), (0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 0, 0, 0, 1, 0, 6, 1, 7, 8, 8, 0, 1, 1, 1, 1, 7, 7, 2, 8, 8, 0, 0, 2, 2, 0, 9, 8, 8, 3, 8, 0, 1, 1, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 6, 7, 9, 9, 5, 0, 0, 1, 0, 6, 6, 7, 9, 9, 0, 6, 0, 1, 0, 7, 7, 7, 9, 9, 0, 0, 7, 1, 0, 6, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 7, 9, 9, 0, 0, 0, 1, 9],
  demands := [(5, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2653_valid : lpqSparseCertificateCheck lpqOrder10Cert2653 = true := by
  decide +kernel

theorem lpqOrder10Cert2653_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2653 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2653_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2653.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2653 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2653 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2653 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2653 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2653 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2653 lpqOrder10Cert2653_semantic_valid) s

theorem lpqOrder10Cert2653_real_primal_bound (x : Fin lpqOrder10Cert2653.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2653 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2653 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2653 lpqOrder10Cert2653_valid x h

def lpqOrder10Cert2654 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7404,
  edges := [(0, 5), (0, 7), (1, 6), (1, 7), (2, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 1, 1, 1, 1, 1, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 2, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 2, 2, 2, 1, 1, 1, 1, 3, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 8, 0, 5, 5, 7, 1, 6, 8, 8, 8, 1, 1, 6, 6, 7, 6, 2, 8, 8, 8, 2, 2, 6, 6, 5, 6, 6, 3, 8, 8, 8, 9, 3, 3, 5, 6, 6, 8, 4, 8, 8, 9, 4, 4, 5, 7, 7, 8, 8, 5, 8, 0, 5, 5, 7, 6, 6, 8, 8, 8, 6, 1, 6, 6, 7, 7, 7, 9, 9, 0, 1, 7, 5, 7, 5, 6, 6, 8, 8, 8, 8, 9, 8, 3, 5, 6, 6, 9, 9, 9, 9, 9, 3, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2654_valid : lpqSparseCertificateCheck lpqOrder10Cert2654 = true := by
  decide +kernel

theorem lpqOrder10Cert2654_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2654 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2654_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2654.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2654 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2654 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2654 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2654 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2654 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2654 lpqOrder10Cert2654_semantic_valid) s

theorem lpqOrder10Cert2654_real_primal_bound (x : Fin lpqOrder10Cert2654.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2654 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2654 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2654 lpqOrder10Cert2654_valid x h

def lpqOrder10Cert2655 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7407,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 4, 3, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 4, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 2, 7, 1, 6, 8, 8, 0, 1, 1, 1, 2, 7, 6, 2, 9, 8, 0, 2, 2, 1, 2, 8, 8, 9, 3, 8, 0, 1, 0, 3, 3, 8, 8, 7, 8, 4, 0, 1, 0, 4, 3, 5, 7, 7, 8, 8, 5, 1, 0, 0, 2, 7, 6, 6, 8, 8, 0, 6, 1, 1, 2, 7, 7, 7, 8, 8, 0, 1, 7, 0, 2, 8, 8, 7, 8, 8, 0, 1, 0, 8, 3, 7, 6, 9, 9, 8, 0, 2, 2, 3, 9],
  demands := [(2, 4), (5, 6), (5, 9)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2655_valid : lpqSparseCertificateCheck lpqOrder10Cert2655 = true := by
  decide +kernel

theorem lpqOrder10Cert2655_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2655 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2655_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2655.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2655 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2655 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2655 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2655 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2655 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2655 lpqOrder10Cert2655_semantic_valid) s

theorem lpqOrder10Cert2655_real_primal_bound (x : Fin lpqOrder10Cert2655.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2655 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2655 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2655 lpqOrder10Cert2655_valid x h

def lpqOrder10Cert2656 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7408,
  edges := [(0, 5), (0, 7), (0, 8), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 3, 1, 3, 3, 3, 3, 0, 4, 2, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 3, 1, 3, 4, 2, 2, 2, 0],
  parents := [0, 7, 7, 8, 8, 0, 1, 0, 0, 1, 7, 1, 6, 8, 8, 0, 1, 1, 1, 1, 7, 6, 2, 8, 8, 0, 2, 2, 2, 1, 8, 8, 8, 3, 8, 0, 1, 0, 3, 3, 8, 8, 8, 8, 4, 0, 1, 0, 4, 1, 5, 7, 7, 8, 8, 5, 1, 0, 0, 1, 7, 6, 6, 8, 8, 0, 6, 1, 1, 1, 7, 7, 7, 8, 8, 0, 1, 7, 0, 1, 8, 8, 8, 8, 8, 0, 1, 0, 8, 1, 7, 9, 6, 9, 8, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 9)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2656_valid : lpqSparseCertificateCheck lpqOrder10Cert2656 = true := by
  decide +kernel

theorem lpqOrder10Cert2656_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2656 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2656_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2656.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2656 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2656 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2656 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2656 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2656 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2656 lpqOrder10Cert2656_semantic_valid) s

theorem lpqOrder10Cert2656_real_primal_bound (x : Fin lpqOrder10Cert2656.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2656 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2656 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2656 lpqOrder10Cert2656_valid x h

def lpqOrder10Cert2657 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7420,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 5, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 7, 9, 0, 1, 1, 2, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 9, 6, 2, 8, 9, 0, 2, 1, 2, 2, 9, 7, 8, 3, 9, 0, 1, 3, 3, 1, 9, 9, 9, 7, 4, 0, 1, 1, 2, 4, 5, 9, 9, 7, 9, 5, 1, 1, 2, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 9, 6, 8, 8, 9, 0, 2, 3, 8, 2, 9, 9, 9, 7, 9, 0, 1, 1, 2, 9],
  demands := [(0, 3), (3, 4), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2657_valid : lpqSparseCertificateCheck lpqOrder10Cert2657 = true := by
  decide +kernel

theorem lpqOrder10Cert2657_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2657 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2657_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2657.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2657 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2657 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2657 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2657 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2657 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2657 lpqOrder10Cert2657_semantic_valid) s

theorem lpqOrder10Cert2657_real_primal_bound (x : Fin lpqOrder10Cert2657.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2657 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2657 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2657 lpqOrder10Cert2657_valid x h

def lpqOrder10Cert2658 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7422,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 2, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 9, 6, 2, 8, 9, 0, 2, 1, 2, 2, 9, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 2, 4, 5, 9, 9, 9, 9, 5, 1, 1, 2, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 9, 6, 8, 8, 9, 0, 2, 3, 8, 2, 9, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2658_valid : lpqSparseCertificateCheck lpqOrder10Cert2658 = true := by
  decide +kernel

theorem lpqOrder10Cert2658_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2658 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2658_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2658.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2658 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2658 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2658 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2658 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2658 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2658 lpqOrder10Cert2658_semantic_valid) s

theorem lpqOrder10Cert2658_real_primal_bound (x : Fin lpqOrder10Cert2658.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2658 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2658 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2658 lpqOrder10Cert2658_valid x h

def lpqOrder10Cert2659 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7430,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 4, 3, 1, 3, 1, 3, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 4, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 3, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 2, 3, 0, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 1, 8, 7, 8, 3, 9, 0, 1, 3, 3, 1, 9, 9, 8, 8, 4, 0, 1, 1, 0, 4, 5, 9, 8, 8, 9, 5, 2, 3, 0, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 9, 8, 8, 9, 0, 2, 3, 8, 0, 9, 9, 8, 8, 9, 0, 1, 1, 0, 9],
  demands := [(2, 4), (3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2659_valid : lpqSparseCertificateCheck lpqOrder10Cert2659 = true := by
  decide +kernel

theorem lpqOrder10Cert2659_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2659 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2659_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2659.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2659 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2659 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2659 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2659 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2659 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2659 lpqOrder10Cert2659_semantic_valid) s

theorem lpqOrder10Cert2659_real_primal_bound (x : Fin lpqOrder10Cert2659.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2659 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2659 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2659 lpqOrder10Cert2659_valid x h

def lpqOrder10Cert2660 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7431,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 2, 3, 0, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 1, 9, 9, 9, 8, 4, 0, 1, 1, 0, 4, 5, 9, 8, 8, 9, 5, 2, 3, 0, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 9, 8, 8, 9, 0, 2, 3, 8, 0, 9, 9, 9, 8, 9, 0, 1, 1, 0, 9],
  demands := [(3, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2660_valid : lpqSparseCertificateCheck lpqOrder10Cert2660 = true := by
  decide +kernel

theorem lpqOrder10Cert2660_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2660 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2660_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2660.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2660 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2660 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2660 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2660 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2660 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2660 lpqOrder10Cert2660_semantic_valid) s

theorem lpqOrder10Cert2660_real_primal_bound (x : Fin lpqOrder10Cert2660.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2660 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2660 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2660 lpqOrder10Cert2660_valid x h

def lpqOrder10Cert2661 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7432,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 2, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 6, 9, 9, 4, 0, 2, 3, 0, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 2, 2, 8, 7, 6, 7, 9, 0, 1, 7, 3, 3, 8, 6, 8, 8, 9, 0, 2, 3, 8, 0, 9, 6, 9, 9, 9, 0, 2, 3, 0, 9],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2661_valid : lpqSparseCertificateCheck lpqOrder10Cert2661 = true := by
  decide +kernel

theorem lpqOrder10Cert2661_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2661 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2661_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2661.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2661 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2661 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2661 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2661 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2661 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2661 lpqOrder10Cert2661_semantic_valid) s

theorem lpqOrder10Cert2661_real_primal_bound (x : Fin lpqOrder10Cert2661.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2661 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2661 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2661 lpqOrder10Cert2661_valid x h

def lpqOrder10Cert2662 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7433,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0, 5, 3, 3, 3, 1, 1, 5, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 3, 8, 9, 9, 9, 4, 0, 1, 1, 2, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 6, 8, 8, 9, 0, 2, 3, 8, 2, 8, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (0, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2662_valid : lpqSparseCertificateCheck lpqOrder10Cert2662 = true := by
  decide +kernel

theorem lpqOrder10Cert2662_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2662 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2662_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2662.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2662 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2662 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2662 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2662 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2662 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2662 lpqOrder10Cert2662_semantic_valid) s

theorem lpqOrder10Cert2662_real_primal_bound (x : Fin lpqOrder10Cert2662.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2662 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2662 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2662 lpqOrder10Cert2662_valid x h

def lpqOrder10Cert2663 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7434,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 2, 3, 0, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 0, 4, 5, 9, 8, 8, 9, 5, 2, 3, 0, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 9, 8, 8, 9, 0, 2, 3, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2663_valid : lpqSparseCertificateCheck lpqOrder10Cert2663 = true := by
  decide +kernel

theorem lpqOrder10Cert2663_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2663 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2663_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2663.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2663 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2663 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2663 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2663 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2663 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2663 lpqOrder10Cert2663_semantic_valid) s

theorem lpqOrder10Cert2663_real_primal_bound (x : Fin lpqOrder10Cert2663.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2663 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2663 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2663 lpqOrder10Cert2663_valid x h

def lpqOrder10Cert2664 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7445,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 2, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 9, 0, 0, 3, 1, 0, 6, 1, 8, 9, 8, 0, 1, 2, 1, 0, 9, 8, 2, 7, 8, 0, 1, 2, 2, 3, 9, 8, 7, 3, 9, 0, 0, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 6, 8, 9, 9, 5, 0, 3, 1, 0, 6, 6, 8, 9, 9, 0, 6, 3, 1, 0, 9, 8, 7, 7, 8, 0, 1, 7, 2, 3, 6, 8, 8, 7, 8, 0, 1, 2, 8, 4, 9, 6, 7, 9, 9, 0, 0, 3, 4, 9],
  demands := [(0, 2), (1, 3), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2664_valid : lpqSparseCertificateCheck lpqOrder10Cert2664 = true := by
  decide +kernel

theorem lpqOrder10Cert2664_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2664 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2664_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2664.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2664 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2664 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2664 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2664 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2664 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2664 lpqOrder10Cert2664_semantic_valid) s

theorem lpqOrder10Cert2664_real_primal_bound (x : Fin lpqOrder10Cert2664.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2664 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2664 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2664 lpqOrder10Cert2664_valid x h

def lpqOrder10Cert2665 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7448,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 4, 2, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 3, 5, 3, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 2, 0, 7, 1, 8, 7, 8, 0, 1, 2, 1, 4, 7, 8, 2, 7, 8, 0, 1, 2, 2, 0, 7, 8, 7, 3, 9, 0, 1, 3, 2, 3, 9, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 8, 7, 7, 9, 5, 1, 0, 2, 0, 7, 6, 8, 7, 8, 0, 6, 2, 1, 4, 7, 8, 7, 7, 9, 0, 1, 7, 2, 0, 7, 8, 8, 7, 8, 0, 1, 2, 8, 4, 9, 8, 7, 9, 9, 0, 1, 0, 4, 9],
  demands := [(0, 1), (1, 3), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (161, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2665_valid : lpqSparseCertificateCheck lpqOrder10Cert2665 = true := by
  decide +kernel

theorem lpqOrder10Cert2665_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2665 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2665_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2665.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2665 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2665 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2665 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2665 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2665 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2665 lpqOrder10Cert2665_semantic_valid) s

theorem lpqOrder10Cert2665_real_primal_bound (x : Fin lpqOrder10Cert2665.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2665 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2665 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2665 lpqOrder10Cert2665_valid x h

def lpqOrder10Cert2666 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7451,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 1, 3, 3, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 8, 8, 9, 0, 9, 9, 0, 5, 8, 1, 6, 7, 9, 9, 1, 1, 2, 6, 8, 6, 2, 8, 9, 9, 2, 1, 2, 6, 8, 7, 8, 3, 9, 9, 1, 3, 3, 7, 5, 6, 6, 7, 4, 9, 9, 9, 0, 4, 5, 6, 8, 8, 9, 5, 9, 9, 0, 5, 8, 6, 6, 7, 9, 9, 6, 1, 2, 6, 8, 7, 6, 7, 9, 9, 1, 7, 3, 7, 8, 6, 8, 8, 9, 0, 2, 3, 8, 5, 5, 6, 6, 7, 9, 9, 9, 9, 0, 9],
  demands := [(0, 1), (4, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2666_valid : lpqSparseCertificateCheck lpqOrder10Cert2666 = true := by
  decide +kernel

theorem lpqOrder10Cert2666_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2666 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2666_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2666.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2666 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2666 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2666 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2666 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2666 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2666 lpqOrder10Cert2666_semantic_valid) s

theorem lpqOrder10Cert2666_real_primal_bound (x : Fin lpqOrder10Cert2666.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2666 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2666 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2666 lpqOrder10Cert2666_valid x h

def lpqOrder10Cert2667 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7452,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 3, 1, 3, 3, 1, 2, 4, 0, 2, 2, 3, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 8, 8, 9, 0, 9, 9, 0, 5, 8, 1, 6, 7, 9, 9, 1, 1, 2, 6, 8, 6, 2, 8, 9, 9, 2, 1, 2, 6, 8, 7, 8, 3, 9, 9, 1, 3, 3, 7, 5, 6, 6, 7, 4, 9, 9, 9, 9, 4, 5, 6, 8, 8, 9, 5, 9, 9, 0, 5, 8, 6, 6, 7, 9, 9, 6, 1, 2, 6, 8, 7, 6, 7, 9, 9, 1, 7, 3, 7, 8, 6, 8, 8, 9, 0, 2, 3, 8, 8, 5, 6, 6, 7, 9, 9, 9, 9, 9, 9],
  demands := [(0, 1)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2667_valid : lpqSparseCertificateCheck lpqOrder10Cert2667 = true := by
  decide +kernel

theorem lpqOrder10Cert2667_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2667 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2667_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2667.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2667 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2667 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2667 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2667 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2667 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2667 lpqOrder10Cert2667_semantic_valid) s

theorem lpqOrder10Cert2667_real_primal_bound (x : Fin lpqOrder10Cert2667.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2667 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2667 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2667 lpqOrder10Cert2667_valid x h

def lpqOrder10Cert2668 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7453,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 3, 1, 4, 0, 2, 2, 4, 5, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 5, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 2, 3, 2, 0, 9, 1, 6, 7, 9, 0, 1, 1, 1, 2, 9, 6, 2, 8, 9, 0, 2, 1, 2, 2, 9, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 6, 9, 9, 4, 0, 2, 3, 2, 4, 5, 6, 9, 9, 9, 5, 2, 3, 2, 0, 9, 6, 6, 7, 9, 0, 6, 1, 1, 2, 9, 7, 6, 7, 9, 0, 1, 7, 1, 3, 9, 8, 8, 8, 9, 0, 1, 1, 8, 2, 9, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2668_valid : lpqSparseCertificateCheck lpqOrder10Cert2668 = true := by
  decide +kernel

theorem lpqOrder10Cert2668_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2668 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2668_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2668.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2668 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2668 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2668 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2668 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2668 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2668 lpqOrder10Cert2668_semantic_valid) s

theorem lpqOrder10Cert2668_real_primal_bound (x : Fin lpqOrder10Cert2668.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2668 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2668 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2668 lpqOrder10Cert2668_valid x h

def lpqOrder10Cert2669 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7454,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 9, 0, 1, 1, 1, 1, 9, 6, 2, 8, 9, 0, 2, 1, 2, 2, 9, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 1, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 9, 0, 6, 1, 1, 1, 9, 7, 6, 7, 9, 0, 1, 7, 1, 1, 9, 8, 8, 8, 9, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2669_valid : lpqSparseCertificateCheck lpqOrder10Cert2669 = true := by
  decide +kernel

theorem lpqOrder10Cert2669_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2669 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2669_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2669.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2669 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2669 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2669 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2669 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2669 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2669 lpqOrder10Cert2669_semantic_valid) s

theorem lpqOrder10Cert2669_real_primal_bound (x : Fin lpqOrder10Cert2669.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2669 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2669 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2669 lpqOrder10Cert2669_valid x h

def lpqOrder10Cert2670 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7457,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 8, 9, 9, 4, 0, 2, 3, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 1, 2, 8, 7, 6, 7, 9, 0, 1, 7, 1, 3, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 8, 9, 9, 9, 0, 2, 3, 0, 9],
  demands := [(1, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2670_valid : lpqSparseCertificateCheck lpqOrder10Cert2670 = true := by
  decide +kernel

theorem lpqOrder10Cert2670_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2670 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2670_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2670.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2670 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2670 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2670 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2670 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2670 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2670 lpqOrder10Cert2670_semantic_valid) s

theorem lpqOrder10Cert2670_real_primal_bound (x : Fin lpqOrder10Cert2670.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2670 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2670 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2670 lpqOrder10Cert2670_valid x h

def lpqOrder10Cert2671 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7458,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 1, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 3, 9, 9, 9, 9, 4, 0, 1, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 1, 1, 8, 7, 6, 7, 9, 0, 1, 7, 1, 1, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2671_valid : lpqSparseCertificateCheck lpqOrder10Cert2671 = true := by
  decide +kernel

theorem lpqOrder10Cert2671_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2671 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2671_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2671.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2671 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2671 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2671 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2671 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2671 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2671 lpqOrder10Cert2671_semantic_valid) s

theorem lpqOrder10Cert2671_real_primal_bound (x : Fin lpqOrder10Cert2671.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2671 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2671 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2671 lpqOrder10Cert2671_valid x h

def lpqOrder10Cert2672 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7461,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 5, 3, 1, 3, 4, 0, 2, 4, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 4, 3, 5, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 5, 3, 3, 5, 0, 6, 4, 2, 4, 5, 1, 3, 5, 3, 6, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 9, 0, 1, 2, 0, 2, 8, 1, 9, 7, 9, 0, 1, 2, 2, 1, 8, 9, 2, 7, 9, 0, 1, 2, 2, 2, 8, 9, 7, 3, 9, 0, 1, 3, 3, 2, 8, 9, 9, 7, 4, 0, 1, 2, 2, 4, 5, 9, 8, 8, 9, 5, 1, 2, 0, 2, 8, 6, 9, 7, 9, 0, 6, 2, 2, 1, 8, 9, 7, 7, 9, 0, 1, 7, 2, 2, 8, 9, 8, 8, 9, 0, 1, 2, 8, 2, 8, 9, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 4), (1, 3), (3, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(297, ((25 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((1 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2672_valid : lpqSparseCertificateCheck lpqOrder10Cert2672 = true := by
  decide +kernel

theorem lpqOrder10Cert2672_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2672 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2672_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2672.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2672 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2672 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2672 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2672 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2672 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2672 lpqOrder10Cert2672_semantic_valid) s

theorem lpqOrder10Cert2672_real_primal_bound (x : Fin lpqOrder10Cert2672.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2672 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2672 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2672 lpqOrder10Cert2672_valid x h

def lpqOrder10Cert2673 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7463,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 1, 3, 3, 5, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 4, 2, 0, 2, 4, 5, 1, 3, 1, 3, 4, 2, 2, 0, 4, 5, 3, 1, 1, 3, 2, 2, 4, 4, 0, 3, 3, 3, 5, 1, 1, 3, 5, 5, 3, 0, 4, 4, 6, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 5, 6, 2, 2, 0, 4, 1, 1, 3, 3, 1, 2, 2, 2, 4, 0],
  parents := [0, 9, 6, 7, 9, 0, 1, 1, 2, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 9, 6, 2, 8, 9, 0, 2, 1, 2, 1, 9, 7, 8, 3, 9, 0, 1, 3, 3, 1, 9, 9, 6, 7, 4, 0, 1, 1, 2, 4, 5, 9, 6, 7, 9, 5, 1, 1, 2, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 9, 6, 8, 8, 9, 0, 2, 3, 8, 1, 9, 9, 6, 7, 9, 0, 1, 1, 2, 9],
  demands := [(0, 2), (0, 3), (2, 4), (3, 4), (5, 6), (5, 7), (5, 8), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(231, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(6, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2673_valid : lpqSparseCertificateCheck lpqOrder10Cert2673 = true := by
  decide +kernel

theorem lpqOrder10Cert2673_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2673 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2673_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2673.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2673 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2673 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2673 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2673 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2673 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2673 lpqOrder10Cert2673_semantic_valid) s

theorem lpqOrder10Cert2673_real_primal_bound (x : Fin lpqOrder10Cert2673.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2673 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2673 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2673 lpqOrder10Cert2673_valid x h

def lpqOrder10Cert2674 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7465,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 4, 4, 4, 3, 1, 5, 3, 5, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 4, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 5, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 2, 6, 1, 8, 8, 8, 0, 1, 2, 0, 2, 8, 6, 2, 7, 8, 0, 0, 2, 2, 2, 8, 6, 7, 3, 8, 0, 0, 3, 3, 2, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 2, 6, 6, 8, 8, 8, 0, 6, 2, 0, 2, 8, 6, 7, 7, 8, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 2, 8, 6, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2674_valid : lpqSparseCertificateCheck lpqOrder10Cert2674 = true := by
  decide +kernel

theorem lpqOrder10Cert2674_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2674 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2674_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2674.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2674 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2674 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2674 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2674 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2674 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2674 lpqOrder10Cert2674_semantic_valid) s

theorem lpqOrder10Cert2674_real_primal_bound (x : Fin lpqOrder10Cert2674.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2674 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2674 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2674 lpqOrder10Cert2674_valid x h

def lpqOrder10Cert2675 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7466,
  edges := [(0, 5), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 1, 3, 3, 1, 3, 2, 0, 2, 4, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 4, 4, 2, 2, 0, 5, 5, 3, 3, 1, 1, 3, 3, 5, 5, 0, 4, 4, 2, 4, 3, 1, 3, 5, 5, 4, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 9, 0, 1, 2, 0, 2, 8, 1, 8, 7, 9, 0, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 1, 2, 2, 2, 8, 8, 7, 3, 9, 0, 1, 3, 2, 3, 8, 8, 9, 9, 4, 0, 1, 2, 2, 4, 5, 8, 8, 7, 9, 5, 1, 2, 0, 2, 8, 6, 8, 7, 9, 0, 6, 2, 1, 2, 8, 8, 7, 7, 9, 0, 1, 7, 2, 2, 8, 8, 8, 7, 9, 0, 1, 2, 8, 2, 8, 8, 9, 9, 9, 0, 1, 2, 2, 9],
  demands := [(0, 3), (0, 4), (1, 3), (1, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2675_valid : lpqSparseCertificateCheck lpqOrder10Cert2675 = true := by
  decide +kernel

theorem lpqOrder10Cert2675_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2675 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2675_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2675.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2675 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2675 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2675 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2675 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2675 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2675 lpqOrder10Cert2675_semantic_valid) s

theorem lpqOrder10Cert2675_real_primal_bound (x : Fin lpqOrder10Cert2675.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2675 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2675 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2675 lpqOrder10Cert2675_valid x h

def lpqOrder10Cert2676 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7467,
  edges := [(0, 5), (0, 6), (1, 6), (1, 7), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 6, 1, 1, 3, 5, 5, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 7, 5, 3, 1, 1, 6, 4, 2, 2, 0, 7, 5, 3, 1, 3, 1, 3, 5, 7, 7, 0, 2, 4, 6, 6, 1, 1, 3, 5, 5, 2, 0, 2, 4, 4, 3, 1, 1, 3, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 6, 4, 2, 0, 2, 5, 3, 1, 1, 3, 6, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 0, 0, 1, 2, 2, 6, 1, 7, 8, 8, 0, 1, 1, 2, 2, 6, 7, 2, 8, 8, 0, 1, 2, 2, 2, 6, 7, 8, 3, 8, 0, 1, 2, 3, 3, 6, 7, 8, 8, 4, 0, 1, 2, 4, 2, 5, 6, 7, 8, 8, 5, 0, 1, 2, 2, 6, 6, 7, 8, 8, 0, 6, 1, 2, 2, 6, 7, 7, 8, 8, 0, 1, 7, 2, 2, 6, 7, 8, 8, 8, 0, 1, 2, 8, 2, 6, 7, 9, 9, 8, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (5, 7), (5, 8), (5, 9), (6, 8), (6, 9)],
  weights := [25, 49, 49, 25, 25, 25, 49, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2676_valid : lpqSparseCertificateCheck lpqOrder10Cert2676 = true := by
  decide +kernel

theorem lpqOrder10Cert2676_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2676 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2676_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2676.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2676 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2676 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2676 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2676 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2676 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2676 lpqOrder10Cert2676_semantic_valid) s

theorem lpqOrder10Cert2676_real_primal_bound (x : Fin lpqOrder10Cert2676.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2676 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2676 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2676 lpqOrder10Cert2676_valid x h

def lpqOrder10Cert2677 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7468,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 6, 1, 1, 5, 3, 5, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 1, 3, 6, 4, 2, 4, 0, 7, 5, 3, 3, 1, 1, 3, 5, 5, 7, 0, 2, 6, 4, 6, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 6, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 1, 2, 6, 1, 8, 8, 9, 0, 1, 2, 1, 2, 6, 8, 2, 7, 9, 0, 1, 2, 2, 2, 6, 8, 7, 3, 9, 0, 1, 3, 3, 2, 6, 8, 9, 7, 4, 0, 1, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 1, 2, 6, 6, 8, 8, 9, 0, 6, 2, 1, 2, 6, 8, 7, 7, 9, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 2, 6, 8, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 4), (3, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2677_valid : lpqSparseCertificateCheck lpqOrder10Cert2677 = true := by
  decide +kernel

theorem lpqOrder10Cert2677_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2677 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2677_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2677.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2677 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2677 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2677 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2677 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2677 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2677 lpqOrder10Cert2677_semantic_valid) s

theorem lpqOrder10Cert2677_real_primal_bound (x : Fin lpqOrder10Cert2677.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2677 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2677 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2677 lpqOrder10Cert2677_valid x h

def lpqOrder10Cert2678 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7469,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 1, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 4, 2, 4, 0, 5, 5, 3, 3, 1, 1, 3, 3, 3, 5, 0, 2, 4, 2, 4, 1, 1, 3, 3, 5, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 2, 6, 1, 8, 8, 9, 0, 1, 2, 1, 2, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 2, 8, 8, 9, 7, 4, 0, 0, 2, 2, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 2, 6, 6, 8, 8, 9, 0, 6, 2, 0, 2, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 2, 8, 8, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 4), (1, 4), (3, 4), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(330, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2678_valid : lpqSparseCertificateCheck lpqOrder10Cert2678 = true := by
  decide +kernel

theorem lpqOrder10Cert2678_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2678 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2678_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2678.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2678 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2678 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2678 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2678 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2678 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2678 lpqOrder10Cert2678_semantic_valid) s

theorem lpqOrder10Cert2678_real_primal_bound (x : Fin lpqOrder10Cert2678.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2678 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2678 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2678 lpqOrder10Cert2678_valid x h

def lpqOrder10Cert2679 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7470,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 6, 4, 1, 1, 5, 3, 5, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 3, 6, 4, 2, 0, 2, 7, 5, 1, 3, 1, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 7, 5, 0, 2, 6, 4, 6, 1, 1, 3, 5, 3, 2, 0, 4, 2, 4, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 5, 3, 3, 1, 1, 6, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 2, 1, 4, 6, 1, 8, 7, 8, 0, 1, 2, 1, 4, 6, 8, 2, 7, 8, 0, 1, 2, 2, 3, 6, 8, 7, 3, 9, 0, 1, 3, 2, 3, 6, 8, 8, 9, 4, 0, 1, 2, 4, 4, 5, 6, 8, 7, 8, 5, 0, 2, 1, 4, 6, 6, 8, 7, 8, 0, 6, 2, 1, 4, 6, 8, 7, 7, 8, 0, 1, 7, 2, 3, 6, 8, 8, 7, 8, 0, 1, 2, 8, 4, 6, 8, 7, 9, 9, 0, 1, 3, 4, 9],
  demands := [(0, 2), (0, 3), (0, 4), (1, 3), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 49, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2679_valid : lpqSparseCertificateCheck lpqOrder10Cert2679 = true := by
  decide +kernel

theorem lpqOrder10Cert2679_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2679 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2679_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2679.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2679 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2679 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2679 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2679 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2679 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2679 lpqOrder10Cert2679_semantic_valid) s

theorem lpqOrder10Cert2679_real_primal_bound (x : Fin lpqOrder10Cert2679.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2679 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2679 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2679 lpqOrder10Cert2679_valid x h

def lpqOrder10Cert2680 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7471,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 3, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 4, 4, 2, 0, 2, 5, 5, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 4, 1, 1, 3, 5, 3, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 2, 0, 4, 6, 1, 8, 7, 8, 0, 1, 2, 1, 4, 8, 8, 2, 7, 8, 0, 0, 2, 2, 3, 8, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 6, 8, 7, 8, 5, 0, 2, 0, 4, 6, 6, 8, 7, 8, 0, 6, 2, 0, 4, 8, 8, 7, 7, 8, 0, 0, 7, 2, 3, 8, 8, 8, 7, 8, 0, 0, 2, 8, 4, 8, 8, 7, 9, 9, 0, 0, 3, 4, 9],
  demands := [(0, 3), (1, 3), (5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(324, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2680_valid : lpqSparseCertificateCheck lpqOrder10Cert2680 = true := by
  decide +kernel

theorem lpqOrder10Cert2680_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2680 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2680_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2680.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2680 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2680 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2680 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2680 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2680 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2680 lpqOrder10Cert2680_semantic_valid) s

theorem lpqOrder10Cert2680_real_primal_bound (x : Fin lpqOrder10Cert2680.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2680 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2680 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2680 lpqOrder10Cert2680_valid x h

def lpqOrder10Cert2681 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7472,
  edges := [(0, 5), (0, 6), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 4, 1, 1, 5, 3, 5, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 5, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 4, 2, 2, 2, 0, 5, 3, 3, 1, 1, 1, 3, 5, 5, 5, 0, 2, 6, 4, 6, 1, 1, 3, 3, 3, 2, 0, 4, 2, 4, 5, 3, 1, 1, 3, 6, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 6, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 1, 2, 6, 1, 8, 8, 8, 0, 1, 2, 1, 2, 6, 8, 2, 7, 8, 0, 1, 2, 2, 2, 6, 8, 7, 3, 8, 0, 1, 3, 3, 2, 6, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 1, 2, 6, 6, 8, 8, 8, 0, 6, 2, 1, 2, 6, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 8, 8, 0, 1, 2, 8, 2, 6, 8, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 2), (0, 3), (0, 4), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 49, 25, 25],
  dualCuts := [(462, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2681_valid : lpqSparseCertificateCheck lpqOrder10Cert2681 = true := by
  decide +kernel

theorem lpqOrder10Cert2681_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2681 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2681_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2681.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2681 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2681 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2681 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2681 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2681 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2681 lpqOrder10Cert2681_semantic_valid) s

theorem lpqOrder10Cert2681_real_primal_bound (x : Fin lpqOrder10Cert2681.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2681 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2681 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2681 lpqOrder10Cert2681_valid x h

def lpqOrder10Cert2682 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7473,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 4, 1, 1, 3, 3, 3, 2, 0, 4, 2, 4, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 2, 6, 1, 8, 8, 8, 0, 1, 2, 1, 2, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 8, 0, 0, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 2, 6, 6, 8, 8, 8, 0, 6, 2, 0, 2, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 2, 8, 8, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(5, 7), (5, 9), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(463, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2682_valid : lpqSparseCertificateCheck lpqOrder10Cert2682 = true := by
  decide +kernel

theorem lpqOrder10Cert2682_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2682 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2682_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2682.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2682 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2682 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2682 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2682 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2682 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2682 lpqOrder10Cert2682_semantic_valid) s

theorem lpqOrder10Cert2682_real_primal_bound (x : Fin lpqOrder10Cert2682.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2682 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2682 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2682 lpqOrder10Cert2682_valid x h

def lpqOrder10Cert2683 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7480,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 2, 4, 1, 5, 1, 3, 2, 4, 0, 2, 4, 2, 3, 1, 3, 1, 4, 6, 2, 0, 6, 4, 5, 1, 5, 3, 2, 2, 4, 6, 0, 4, 3, 5, 1, 3, 2, 4, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 5, 3, 4, 0, 4, 2, 1, 1, 3, 5, 1, 3, 2, 4, 0, 2, 1, 3, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 8, 9, 0, 2, 0, 0, 6, 1, 9, 7, 8, 9, 1, 2, 1, 0, 9, 6, 2, 7, 8, 9, 0, 2, 0, 2, 9, 6, 7, 3, 8, 9, 0, 3, 0, 2, 8, 8, 9, 7, 4, 9, 0, 2, 4, 0, 9, 6, 9, 7, 8, 5, 0, 2, 0, 5, 6, 6, 9, 7, 8, 9, 6, 2, 0, 0, 9, 6, 7, 7, 8, 9, 0, 7, 0, 2, 8, 8, 9, 7, 8, 9, 0, 2, 8, 0, 9, 6, 9, 7, 8, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 5), (2, 4), (3, 4), (3, 5), (4, 5), (6, 7), (7, 8)],
  weights := [25, 25, 49, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((1 : ℚ) / (2 : ℚ))), (68, ((24 : ℚ) / (1 : ℚ))), (70, ((1 : ℚ) / (2 : ℚ))), (342, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((99 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2683_valid : lpqSparseCertificateCheck lpqOrder10Cert2683 = true := by
  decide +kernel

theorem lpqOrder10Cert2683_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2683 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2683_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2683.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2683 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2683 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2683 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2683 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2683 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2683 lpqOrder10Cert2683_semantic_valid) s

theorem lpqOrder10Cert2683_real_primal_bound (x : Fin lpqOrder10Cert2683.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2683 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2683 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2683 lpqOrder10Cert2683_valid x h

def lpqOrder10Cert2684 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7485,
  edges := [(0, 6), (0, 8), (1, 7), (1, 8), (1, 9), (2, 7), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 4, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 2, 2, 2, 3, 1, 1, 1, 4, 2, 0, 2, 4, 2, 5, 1, 3, 1, 4, 2, 2, 0, 4, 4, 5, 1, 3, 3, 2, 2, 4, 4, 0, 4, 3, 3, 1, 3, 4, 2, 2, 4, 4, 0, 5, 3, 3, 1, 1, 3, 5, 5, 3, 5, 0, 4, 2, 4, 3, 1, 1, 1, 3, 3, 4, 0, 2, 2, 1, 1, 3, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 3, 1, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 8, 9, 0, 1, 0, 1, 8, 1, 7, 7, 8, 9, 0, 1, 1, 1, 8, 7, 2, 7, 8, 9, 0, 2, 1, 2, 8, 7, 7, 3, 8, 9, 0, 3, 1, 1, 8, 8, 7, 7, 4, 9, 0, 1, 4, 1, 8, 9, 9, 7, 8, 5, 0, 1, 1, 5, 6, 8, 7, 7, 8, 9, 6, 1, 0, 1, 8, 7, 7, 7, 8, 9, 0, 7, 1, 1, 8, 8, 7, 7, 8, 9, 0, 1, 8, 1, 8, 9, 9, 7, 8, 9, 0, 1, 1, 9],
  demands := [(0, 2), (0, 3), (0, 5), (2, 4), (3, 4), (3, 5), (4, 5), (6, 7), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(343, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2684_valid : lpqSparseCertificateCheck lpqOrder10Cert2684 = true := by
  decide +kernel

theorem lpqOrder10Cert2684_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2684 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2684_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2684.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2684 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2684 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2684 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2684 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2684 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2684 lpqOrder10Cert2684_semantic_valid) s

theorem lpqOrder10Cert2684_real_primal_bound (x : Fin lpqOrder10Cert2684.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2684 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2684 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2684 lpqOrder10Cert2684_valid x h

def lpqOrder10Cert2685 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7486,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 6, 6, 6, 3, 1, 5, 5, 4, 2, 6, 0, 2, 2, 3, 5, 1, 1, 4, 2, 6, 2, 0, 4, 3, 5, 1, 3, 4, 2, 6, 2, 4, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 5, 5, 5, 2, 0, 4, 4, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 3, 1, 5, 1, 3, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 1, 1, 6, 8, 7, 3, 8, 9, 1, 0, 3, 3, 6, 8, 7, 8, 4, 9, 1, 0, 4, 1, 6, 9, 7, 9, 8, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 8, 8, 9, 0, 7, 1, 1, 6, 8, 7, 8, 8, 9, 1, 0, 8, 1, 6, 9, 7, 9, 8, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (4, 5), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25, 25],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [(7, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2685_valid : lpqSparseCertificateCheck lpqOrder10Cert2685 = true := by
  decide +kernel

theorem lpqOrder10Cert2685_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2685 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2685_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2685.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2685 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2685 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2685 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2685 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2685 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2685 lpqOrder10Cert2685_semantic_valid) s

theorem lpqOrder10Cert2685_real_primal_bound (x : Fin lpqOrder10Cert2685.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2685 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2685 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2685 lpqOrder10Cert2685_valid x h

def lpqOrder10Cert2686 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7487,
  edges := [(0, 5), (0, 6), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 7), (4, 9), (7, 8), (8, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 1, 1, 2, 1, 2, 2, 0, 3, 3, 3, 3, 1, 2, 1, 2, 3, 3, 0, 2, 2, 4, 4, 1, 2, 1, 3, 3, 2, 0, 4, 4, 4, 1, 2, 3, 3, 3, 2, 4, 0, 4, 4, 3, 2, 1, 1, 3, 4, 4, 4, 0, 2, 3, 2, 3, 1, 1, 4, 4, 4, 2, 0, 3, 2, 3, 2, 2, 1, 1, 3, 3, 3, 0, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 0, 1, 2, 2, 1, 3, 1, 3, 3, 2, 1, 0],
  parents := [0, 6, 7, 7, 9, 0, 0, 8, 0, 8, 6, 1, 7, 7, 9, 0, 1, 8, 1, 8, 8, 8, 2, 7, 9, 0, 0, 2, 7, 2, 8, 8, 7, 3, 9, 0, 0, 3, 7, 2, 8, 8, 9, 7, 4, 0, 0, 2, 9, 4, 5, 6, 7, 7, 9, 5, 0, 8, 0, 8, 6, 6, 7, 7, 9, 0, 6, 8, 0, 8, 8, 8, 7, 7, 9, 0, 0, 7, 7, 2, 8, 8, 7, 7, 9, 0, 0, 8, 8, 8, 8, 8, 9, 7, 9, 0, 0, 2, 9, 9],
  demands := [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (2 : ℚ))), (70, ((25 : ℚ) / (2 : ℚ))), (334, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2686_valid : lpqSparseCertificateCheck lpqOrder10Cert2686 = true := by
  decide +kernel

theorem lpqOrder10Cert2686_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2686 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2686_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2686.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2686 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2686 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2686 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2686 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2686 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2686 lpqOrder10Cert2686_semantic_valid) s

theorem lpqOrder10Cert2686_real_primal_bound (x : Fin lpqOrder10Cert2686.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2686 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2686 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2686 lpqOrder10Cert2686_valid x h

def lpqOrder10Cert2687 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7489,
  edges := [(0, 5), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 1, 5, 3, 1, 3, 4, 0, 2, 4, 2, 5, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 5, 3, 5, 3, 0, 6, 4, 2, 4, 5, 1, 3, 5, 3, 6, 0, 4, 4, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 3, 1, 2, 4, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 9, 8, 7, 8, 0, 1, 2, 0, 2, 8, 1, 9, 7, 9, 0, 1, 2, 2, 1, 8, 9, 2, 7, 8, 0, 1, 2, 2, 2, 8, 9, 7, 3, 8, 0, 1, 3, 2, 2, 8, 9, 8, 7, 4, 0, 1, 2, 4, 4, 5, 9, 8, 7, 8, 5, 1, 2, 0, 2, 8, 6, 9, 7, 9, 0, 6, 2, 2, 1, 8, 9, 7, 7, 8, 0, 1, 7, 2, 2, 8, 9, 8, 7, 8, 0, 1, 2, 8, 2, 8, 9, 9, 7, 9, 0, 1, 2, 2, 9],
  demands := [(0, 1), (0, 3), (1, 3), (3, 4), (5, 6), (5, 7), (5, 9), (6, 7), (6, 8)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(16, ((24 : ℚ) / (1 : ℚ))), (33, ((24 : ℚ) / (1 : ℚ))), (68, ((24 : ℚ) / (1 : ℚ))), (359, ((1 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2687_valid : lpqSparseCertificateCheck lpqOrder10Cert2687 = true := by
  decide +kernel

theorem lpqOrder10Cert2687_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2687 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2687_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2687.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2687 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2687 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2687 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2687 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2687 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2687 lpqOrder10Cert2687_semantic_valid) s

theorem lpqOrder10Cert2687_real_primal_bound (x : Fin lpqOrder10Cert2687.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2687 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2687 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2687 lpqOrder10Cert2687_valid x h

end Erdos23
