module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert2688 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7490,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 6, 8, 1, 3, 5, 1, 7, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 4, 6, 3, 1, 3, 1, 5, 6, 2, 4, 0, 2, 7, 3, 1, 5, 1, 8, 4, 6, 2, 0, 9, 5, 3, 7, 1, 1, 5, 3, 7, 9, 0, 4, 6, 2, 8, 3, 1, 1, 3, 5, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 6, 2, 0, 4, 2, 1, 3, 1, 5, 7, 2, 2, 4, 0, 6, 7, 3, 5, 1, 1, 8, 4, 2, 6, 0],
  parents := [0, 6, 8, 7, 9, 0, 2, 1, 0, 3, 8, 1, 6, 7, 9, 0, 1, 1, 2, 3, 8, 6, 2, 7, 9, 0, 2, 1, 2, 3, 8, 7, 6, 3, 9, 0, 1, 3, 2, 3, 8, 7, 6, 9, 4, 0, 1, 3, 2, 4, 5, 6, 8, 7, 9, 5, 2, 1, 0, 3, 8, 6, 6, 7, 9, 0, 6, 1, 2, 3, 8, 7, 6, 7, 9, 0, 1, 7, 2, 3, 8, 6, 8, 7, 9, 0, 2, 1, 8, 3, 8, 7, 6, 9, 9, 0, 1, 3, 2, 9],
  demands := [(0, 1), (0, 3), (0, 4), (1, 4), (2, 3), (2, 4), (5, 6), (5, 7), (5, 9), (6, 9), (7, 8), (8, 9)],
  weights := [25, 49, 81, 25, 25, 49, 25, 49, 81, 25, 25, 49],
  dualCuts := [(332, ((25 : ℚ) / (1 : ℚ))), (365, ((56 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2688_valid : lpqSparseCertificateCheck lpqOrder10Cert2688 = true := by
  decide +kernel

theorem lpqOrder10Cert2688_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2688 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2688_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2688.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2688 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2688 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2688 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2688 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2688 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2688 lpqOrder10Cert2688_semantic_valid) s

theorem lpqOrder10Cert2688_real_primal_bound (x : Fin lpqOrder10Cert2688.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2688 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2688 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2688 lpqOrder10Cert2688_valid x h

def lpqOrder10Cert2689 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7491,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 3, 3, 1, 3, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 4, 2, 4, 0, 5, 3, 5, 3, 1, 1, 5, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 5, 4, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 2, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 2, 8, 6, 9, 8, 4, 0, 2, 1, 2, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 2, 2, 8, 7, 6, 7, 9, 0, 1, 7, 3, 2, 8, 6, 8, 8, 9, 0, 2, 3, 8, 2, 8, 6, 9, 8, 9, 0, 2, 1, 2, 9],
  demands := [(0, 1), (0, 4), (1, 4), (3, 4), (5, 6), (5, 7), (5, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2689_valid : lpqSparseCertificateCheck lpqOrder10Cert2689 = true := by
  decide +kernel

theorem lpqOrder10Cert2689_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2689 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2689_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2689.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2689 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2689 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2689 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2689 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2689 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2689 lpqOrder10Cert2689_semantic_valid) s

theorem lpqOrder10Cert2689_real_primal_bound (x : Fin lpqOrder10Cert2689.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2689 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2689 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2689 lpqOrder10Cert2689_valid x h

def lpqOrder10Cert2690 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7493,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 4, 2, 4, 0, 5, 3, 5, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 5, 4, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 2, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 2, 8, 6, 9, 8, 4, 0, 2, 1, 2, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 1, 2, 8, 7, 6, 7, 9, 0, 1, 7, 1, 2, 8, 8, 8, 8, 9, 0, 1, 1, 8, 2, 8, 6, 9, 8, 9, 0, 2, 1, 2, 9],
  demands := [(0, 4), (1, 4), (3, 4), (5, 6), (5, 7), (5, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(264, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2690_valid : lpqSparseCertificateCheck lpqOrder10Cert2690 = true := by
  decide +kernel

theorem lpqOrder10Cert2690_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2690 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2690_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2690.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2690 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2690 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2690 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2690 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2690 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2690 lpqOrder10Cert2690_semantic_valid) s

theorem lpqOrder10Cert2690_real_primal_bound (x : Fin lpqOrder10Cert2690.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2690 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2690 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2690 lpqOrder10Cert2690_valid x h

def lpqOrder10Cert2691 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7495,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 1, 3, 5, 1, 3, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 5, 3, 1, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 5, 3, 0, 4, 6, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 6, 2, 0, 4, 2, 1, 3, 1, 3, 1, 2, 2, 4, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 2, 1, 0, 4, 8, 1, 6, 7, 8, 0, 1, 1, 2, 3, 8, 6, 2, 7, 8, 0, 2, 1, 2, 4, 8, 7, 6, 3, 9, 0, 1, 3, 4, 3, 8, 6, 8, 9, 4, 0, 2, 3, 4, 4, 5, 6, 8, 9, 8, 5, 2, 1, 0, 4, 8, 6, 6, 7, 8, 0, 6, 1, 2, 3, 8, 7, 6, 7, 9, 0, 1, 7, 2, 3, 8, 6, 8, 9, 8, 0, 2, 1, 8, 4, 8, 7, 8, 9, 9, 0, 1, 3, 4, 9],
  demands := [(0, 1), (0, 3), (1, 4), (2, 3), (5, 6), (5, 7), (5, 9), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(99, ((1 : ℚ) / (1 : ℚ))), (325, ((24 : ℚ) / (1 : ℚ))), (495, ((24 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2691_valid : lpqSparseCertificateCheck lpqOrder10Cert2691 = true := by
  decide +kernel

theorem lpqOrder10Cert2691_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2691 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2691_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2691.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2691 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2691 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2691 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2691 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2691 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2691 lpqOrder10Cert2691_semantic_valid) s

theorem lpqOrder10Cert2691_real_primal_bound (x : Fin lpqOrder10Cert2691.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2691 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2691 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2691 lpqOrder10Cert2691_valid x h

def lpqOrder10Cert2692 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7497,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 4, 2, 4, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 4, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 4, 4, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 4, 8, 1, 6, 7, 8, 0, 1, 1, 1, 3, 8, 6, 2, 7, 8, 0, 2, 1, 2, 4, 8, 7, 6, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 4, 8, 6, 6, 7, 8, 0, 6, 1, 1, 3, 8, 7, 6, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 7, 8, 0, 1, 1, 8, 4, 8, 7, 8, 9, 9, 0, 1, 3, 4, 9],
  demands := [(0, 3), (2, 3), (5, 6), (5, 7), (5, 9), (6, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(34, ((25 : ℚ) / (2 : ℚ))), (324, ((25 : ℚ) / (2 : ℚ))), (495, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2692_valid : lpqSparseCertificateCheck lpqOrder10Cert2692 = true := by
  decide +kernel

theorem lpqOrder10Cert2692_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2692 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2692_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2692.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2692 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2692 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2692 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2692 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2692 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2692 lpqOrder10Cert2692_semantic_valid) s

theorem lpqOrder10Cert2692_real_primal_bound (x : Fin lpqOrder10Cert2692.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2692 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2692 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2692 lpqOrder10Cert2692_valid x h

def lpqOrder10Cert2693 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7499,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 4, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 4, 2, 4, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 2, 8, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 0, 1, 3, 3, 2, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 2, 8, 6, 6, 7, 8, 0, 6, 1, 1, 2, 8, 7, 6, 7, 8, 0, 1, 7, 1, 2, 8, 8, 8, 8, 8, 0, 1, 1, 8, 2, 8, 6, 9, 8, 9, 0, 2, 1, 2, 9],
  demands := [(5, 6), (5, 7), (5, 9), (7, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2693_valid : lpqSparseCertificateCheck lpqOrder10Cert2693 = true := by
  decide +kernel

theorem lpqOrder10Cert2693_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2693 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2693_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2693.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2693 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2693 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2693 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2693 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2693 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2693 lpqOrder10Cert2693_semantic_valid) s

theorem lpqOrder10Cert2693_real_primal_bound (x : Fin lpqOrder10Cert2693.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2693 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2693 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2693 lpqOrder10Cert2693_valid x h

def lpqOrder10Cert2694 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7506,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 3, 1, 1, 2, 0, 4, 6, 4, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 4, 3, 1, 1, 3, 4, 6, 2, 0, 4, 6, 5, 1, 3, 5, 2, 4, 2, 4, 0, 2, 3, 3, 1, 1, 2, 4, 4, 6, 2, 0, 3, 5, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 5, 1, 1, 3, 5, 4, 0, 2, 4, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 1, 3, 3, 5, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 0, 6, 1, 8, 7, 8, 9, 1, 2, 0, 0, 8, 6, 2, 7, 8, 9, 0, 2, 2, 0, 8, 6, 7, 3, 8, 9, 0, 3, 2, 0, 8, 6, 8, 7, 4, 9, 0, 2, 4, 4, 9, 6, 8, 7, 9, 5, 0, 2, 0, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 0, 8, 6, 7, 7, 8, 9, 0, 7, 2, 0, 8, 6, 8, 7, 8, 9, 0, 2, 8, 0, 9, 6, 8, 7, 9, 9, 0, 2, 0, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (1, 5), (2, 5), (3, 4), (3, 5), (6, 7), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25, 49, 25, 25],
  dualCuts := [(1, ((25 : ℚ) / (1 : ℚ))), (70, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2694_valid : lpqSparseCertificateCheck lpqOrder10Cert2694 = true := by
  decide +kernel

theorem lpqOrder10Cert2694_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2694 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2694_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2694.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2694 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2694 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2694 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2694 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2694 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2694 lpqOrder10Cert2694_semantic_valid) s

theorem lpqOrder10Cert2694_real_primal_bound (x : Fin lpqOrder10Cert2694.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2694 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2694 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2694 lpqOrder10Cert2694_valid x h

def lpqOrder10Cert2695 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7509,
  edges := [(0, 6), (0, 8), (1, 6), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 4, 1, 3, 1, 3, 2, 0, 2, 4, 4, 2, 1, 3, 3, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 4, 2, 0, 4, 4, 5, 1, 3, 3, 2, 4, 2, 4, 0, 4, 3, 3, 1, 3, 4, 2, 2, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 5, 3, 3, 0, 4, 2, 2, 3, 3, 1, 1, 3, 3, 4, 0, 2, 2, 1, 3, 1, 3, 1, 3, 2, 2, 0, 2, 3, 1, 1, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 9, 0, 2, 0, 1, 6, 1, 9, 7, 8, 9, 1, 2, 0, 1, 8, 9, 2, 7, 8, 9, 0, 2, 2, 2, 8, 9, 7, 3, 8, 9, 0, 3, 2, 2, 8, 6, 8, 7, 4, 9, 0, 2, 4, 2, 6, 9, 9, 7, 8, 5, 1, 2, 2, 5, 6, 6, 8, 7, 8, 9, 6, 2, 0, 1, 8, 9, 7, 7, 8, 9, 0, 7, 2, 2, 8, 6, 8, 7, 8, 9, 0, 2, 8, 2, 6, 9, 9, 7, 8, 9, 1, 2, 2, 9],
  demands := [(0, 3), (0, 5), (1, 3), (1, 4), (3, 4), (3, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (2 : ℚ))), (305, ((25 : ℚ) / (2 : ℚ))), (375, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2695_valid : lpqSparseCertificateCheck lpqOrder10Cert2695 = true := by
  decide +kernel

theorem lpqOrder10Cert2695_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2695 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2695_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2695.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2695 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2695 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2695 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2695 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2695 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2695 lpqOrder10Cert2695_semantic_valid) s

theorem lpqOrder10Cert2695_real_primal_bound (x : Fin lpqOrder10Cert2695.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2695 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2695 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2695 lpqOrder10Cert2695_valid x h

def lpqOrder10Cert2696 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7511,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 9), (3, 7), (4, 9), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 1, 1, 1, 1, 1, 0, 0, 1, 0].map (fun x => x != 0),
  distances := [0, 3, 3, 3, 3, 1, 2, 2, 1, 2, 3, 0, 2, 2, 4, 4, 1, 1, 2, 3, 3, 2, 0, 4, 2, 4, 1, 3, 2, 1, 3, 2, 4, 0, 4, 4, 3, 1, 2, 3, 3, 4, 2, 4, 0, 4, 3, 3, 2, 1, 1, 4, 4, 4, 4, 0, 3, 3, 2, 3, 2, 1, 1, 3, 3, 3, 0, 2, 1, 2, 2, 1, 3, 1, 3, 3, 2, 0, 1, 2, 1, 2, 2, 2, 2, 2, 1, 1, 0, 1, 2, 3, 1, 3, 1, 3, 2, 2, 1, 0],
  parents := [0, 6, 6, 7, 9, 0, 8, 8, 0, 8, 8, 1, 6, 7, 9, 0, 1, 1, 6, 2, 8, 6, 2, 7, 9, 0, 2, 1, 6, 2, 8, 7, 6, 3, 9, 0, 1, 3, 7, 8, 8, 6, 9, 7, 4, 0, 2, 8, 9, 4, 5, 6, 6, 7, 9, 5, 8, 8, 0, 8, 8, 6, 6, 7, 9, 0, 6, 1, 6, 2, 8, 7, 6, 7, 9, 0, 1, 7, 7, 8, 8, 6, 6, 7, 9, 0, 8, 8, 8, 8, 8, 6, 9, 7, 9, 0, 2, 8, 9, 9],
  demands := [(1, 4), (1, 5), (2, 3), (2, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (69, ((25 : ℚ) / (2 : ℚ))), (266, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2696_valid : lpqSparseCertificateCheck lpqOrder10Cert2696 = true := by
  decide +kernel

theorem lpqOrder10Cert2696_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2696 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2696_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2696.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2696 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2696 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2696 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2696 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2696 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2696 lpqOrder10Cert2696_semantic_valid) s

theorem lpqOrder10Cert2696_real_primal_bound (x : Fin lpqOrder10Cert2696.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2696 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2696 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2696 lpqOrder10Cert2696_valid x h

def lpqOrder10Cert2697 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7512,
  edges := [(0, 5), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 5, 1, 3, 1, 4, 0, 2, 2, 4, 5, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 5, 3, 3, 1, 1, 5, 3, 3, 3, 0, 6, 2, 4, 2, 5, 1, 3, 3, 5, 6, 0, 4, 2, 4, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 4, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 2, 0, 7, 1, 8, 8, 9, 0, 1, 2, 1, 2, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 0, 9, 8, 9, 7, 4, 0, 1, 0, 2, 4, 5, 8, 7, 7, 9, 5, 1, 0, 2, 0, 7, 6, 8, 8, 9, 0, 6, 2, 1, 2, 7, 8, 7, 7, 9, 0, 1, 7, 2, 0, 7, 8, 8, 8, 9, 0, 1, 2, 8, 2, 9, 8, 9, 7, 9, 0, 1, 0, 2, 9],
  demands := [(0, 1), (1, 4), (3, 4), (5, 6), (5, 8), (6, 7), (6, 9)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(165, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2697_valid : lpqSparseCertificateCheck lpqOrder10Cert2697 = true := by
  decide +kernel

theorem lpqOrder10Cert2697_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2697 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2697_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2697.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2697 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2697 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2697 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2697 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2697 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2697 lpqOrder10Cert2697_semantic_valid) s

theorem lpqOrder10Cert2697_real_primal_bound (x : Fin lpqOrder10Cert2697.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2697 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2697 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2697 lpqOrder10Cert2697_valid x h

def lpqOrder10Cert2698 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7513,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 4, 5, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 3, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 8, 9, 0, 0, 2, 1, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 0, 9, 8, 2, 7, 9, 0, 1, 2, 2, 2, 9, 8, 7, 3, 9, 0, 1, 3, 3, 2, 9, 6, 9, 7, 4, 0, 0, 2, 2, 4, 5, 6, 9, 8, 9, 5, 0, 2, 1, 0, 6, 6, 9, 8, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 9, 0, 1, 7, 2, 2, 6, 8, 8, 8, 9, 0, 1, 2, 8, 2, 9, 6, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 4), (3, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(199, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2698_valid : lpqSparseCertificateCheck lpqOrder10Cert2698 = true := by
  decide +kernel

theorem lpqOrder10Cert2698_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2698 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2698_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2698.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2698 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2698 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2698 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2698 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2698 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2698 lpqOrder10Cert2698_semantic_valid) s

theorem lpqOrder10Cert2698_real_primal_bound (x : Fin lpqOrder10Cert2698.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2698 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2698 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2698 lpqOrder10Cert2698_valid x h

def lpqOrder10Cert2699 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7514,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 3, 5, 3, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 5, 4, 2, 0, 2, 4, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 2, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 0, 9, 6, 9, 8, 4, 0, 2, 3, 0, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 2, 2, 8, 7, 6, 7, 9, 0, 1, 7, 3, 2, 8, 6, 8, 8, 9, 0, 2, 3, 8, 0, 9, 6, 9, 8, 9, 0, 2, 3, 0, 9],
  demands := [(0, 1), (1, 4), (3, 4), (5, 6), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(101, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2699_valid : lpqSparseCertificateCheck lpqOrder10Cert2699 = true := by
  decide +kernel

theorem lpqOrder10Cert2699_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2699 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2699_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2699.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2699 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2699 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2699 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2699 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2699 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2699 lpqOrder10Cert2699_semantic_valid) s

theorem lpqOrder10Cert2699_real_primal_bound (x : Fin lpqOrder10Cert2699.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2699 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2699 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2699 lpqOrder10Cert2699_valid x h

def lpqOrder10Cert2700 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7515,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 4, 6, 4, 3, 1, 5, 5, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 4, 6, 2, 0, 2, 5, 5, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 5, 3, 2, 0, 4, 4, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 3, 5, 1, 1, 1, 4, 4, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 0, 0, 2, 2, 0, 6, 1, 9, 7, 9, 0, 1, 2, 2, 0, 9, 6, 2, 7, 8, 0, 0, 2, 2, 2, 9, 6, 7, 3, 8, 0, 0, 3, 3, 2, 9, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 9, 7, 9, 5, 0, 2, 2, 0, 6, 6, 9, 7, 9, 0, 6, 2, 2, 0, 9, 6, 7, 7, 8, 0, 0, 7, 2, 2, 9, 6, 8, 8, 8, 0, 0, 2, 8, 2, 9, 6, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 2), (1, 3), (1, 4), (5, 7), (5, 8), (6, 7), (6, 8)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2700_valid : lpqSparseCertificateCheck lpqOrder10Cert2700 = true := by
  decide +kernel

theorem lpqOrder10Cert2700_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2700 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2700_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2700.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2700 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2700 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2700 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2700 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2700 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2700 lpqOrder10Cert2700_semantic_valid) s

theorem lpqOrder10Cert2700_real_primal_bound (x : Fin lpqOrder10Cert2700.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2700 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2700 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2700 lpqOrder10Cert2700_valid x h

def lpqOrder10Cert2701 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7516,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 3, 5, 3, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 5, 4, 2, 0, 2, 4, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 4, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 0, 8, 1, 6, 7, 9, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 0, 9, 8, 9, 8, 4, 0, 2, 1, 0, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 0, 8, 6, 6, 7, 9, 0, 6, 1, 1, 2, 8, 7, 6, 7, 9, 0, 1, 7, 1, 2, 8, 8, 8, 8, 9, 0, 1, 1, 8, 0, 9, 8, 9, 8, 9, 0, 2, 1, 0, 9],
  demands := [(1, 4), (3, 4), (5, 6), (5, 7), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(231, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2701_valid : lpqSparseCertificateCheck lpqOrder10Cert2701 = true := by
  decide +kernel

theorem lpqOrder10Cert2701_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2701 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2701_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2701.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2701 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2701 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2701 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2701 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2701 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2701 lpqOrder10Cert2701_semantic_valid) s

theorem lpqOrder10Cert2701_real_primal_bound (x : Fin lpqOrder10Cert2701.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2701 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2701 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2701 lpqOrder10Cert2701_valid x h

def lpqOrder10Cert2702 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7517,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 4, 2, 2, 4, 0, 5, 3, 3, 3, 1, 1, 5, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 1, 8, 9, 9, 7, 4, 0, 1, 1, 2, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 6, 8, 8, 9, 0, 2, 3, 8, 2, 8, 9, 9, 7, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (0, 4), (3, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2702_valid : lpqSparseCertificateCheck lpqOrder10Cert2702 = true := by
  decide +kernel

theorem lpqOrder10Cert2702_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2702 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2702_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2702.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2702 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2702 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2702 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2702 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2702 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2702 lpqOrder10Cert2702_semantic_valid) s

theorem lpqOrder10Cert2702_real_primal_bound (x : Fin lpqOrder10Cert2702.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2702 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2702 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2702 lpqOrder10Cert2702_valid x h

def lpqOrder10Cert2703 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7518,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 6, 2, 1, 3, 5, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 1, 6, 2, 4, 0, 4, 7, 3, 1, 5, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 5, 3, 7, 3, 0, 4, 6, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 6, 2, 0, 4, 2, 1, 3, 1, 5, 1, 2, 2, 4, 0, 2, 3, 1, 1, 3, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 2, 1, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 2, 8, 7, 6, 3, 9, 0, 1, 3, 2, 1, 8, 9, 8, 7, 4, 0, 2, 1, 4, 4, 5, 6, 8, 7, 8, 5, 2, 1, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 2, 1, 8, 6, 8, 7, 8, 0, 2, 1, 8, 2, 8, 9, 9, 7, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (0, 3), (2, 3), (3, 4), (5, 6), (5, 7), (5, 9), (7, 8)],
  weights := [25, 49, 25, 25, 25, 49, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ))), (495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2703_valid : lpqSparseCertificateCheck lpqOrder10Cert2703 = true := by
  decide +kernel

theorem lpqOrder10Cert2703_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2703 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2703_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2703.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2703 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2703 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2703 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2703 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2703 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2703 lpqOrder10Cert2703_semantic_valid) s

theorem lpqOrder10Cert2703_real_primal_bound (x : Fin lpqOrder10Cert2703.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2703 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2703 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2703 lpqOrder10Cert2703_valid x h

def lpqOrder10Cert2704 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7519,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 1, 4, 2, 4, 0, 4, 5, 3, 1, 5, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 4, 2, 1, 3, 1, 5, 1, 2, 2, 4, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 7, 8, 0, 2, 1, 0, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 2, 9, 7, 6, 3, 9, 0, 1, 3, 2, 1, 8, 9, 8, 7, 4, 0, 2, 1, 4, 4, 5, 9, 8, 7, 8, 5, 2, 1, 0, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 2, 1, 8, 9, 8, 7, 8, 0, 2, 1, 8, 0, 9, 9, 9, 7, 9, 0, 1, 1, 0, 9],
  demands := [(0, 3), (2, 3), (3, 4), (5, 6), (5, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2704_valid : lpqSparseCertificateCheck lpqOrder10Cert2704 = true := by
  decide +kernel

theorem lpqOrder10Cert2704_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2704 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2704_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2704.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2704 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2704 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2704 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2704 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2704 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2704 lpqOrder10Cert2704_semantic_valid) s

theorem lpqOrder10Cert2704_real_primal_bound (x : Fin lpqOrder10Cert2704.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2704 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2704 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2704 lpqOrder10Cert2704_valid x h

def lpqOrder10Cert2705 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7520,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 4, 2, 3, 1, 3, 1, 3, 2, 2, 4, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 4, 2, 1, 3, 1, 3, 1, 2, 2, 4, 0, 2, 1, 1, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 9, 8, 0, 2, 1, 0, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 7, 8, 0, 2, 1, 2, 1, 9, 7, 6, 3, 9, 0, 1, 3, 0, 3, 8, 9, 8, 9, 4, 0, 2, 1, 4, 4, 5, 9, 8, 9, 8, 5, 2, 1, 0, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 2, 1, 8, 9, 8, 9, 8, 0, 2, 1, 8, 0, 9, 9, 8, 9, 9, 0, 1, 1, 0, 9],
  demands := [(2, 3), (5, 6), (5, 7), (7, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(99, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2705_valid : lpqSparseCertificateCheck lpqOrder10Cert2705 = true := by
  decide +kernel

theorem lpqOrder10Cert2705_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2705 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2705_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2705.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2705 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2705 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2705 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2705 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2705 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2705 lpqOrder10Cert2705_semantic_valid) s

theorem lpqOrder10Cert2705_real_primal_bound (x : Fin lpqOrder10Cert2705.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2705 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2705 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2705 lpqOrder10Cert2705_valid x h

def lpqOrder10Cert2706 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7521,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 4, 2, 1, 3, 1, 3, 1, 2, 2, 4, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 2, 3, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 2, 2, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 9, 7, 9, 3, 9, 0, 1, 3, 0, 3, 8, 6, 8, 9, 4, 0, 2, 3, 4, 4, 5, 6, 8, 9, 8, 5, 2, 3, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 2, 2, 9, 7, 6, 7, 9, 0, 1, 7, 2, 3, 8, 6, 8, 9, 8, 0, 2, 3, 8, 0, 9, 6, 9, 9, 9, 0, 2, 3, 0, 9],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7), (7, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2706_valid : lpqSparseCertificateCheck lpqOrder10Cert2706 = true := by
  decide +kernel

theorem lpqOrder10Cert2706_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2706 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2706_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2706.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2706 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2706 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2706 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2706 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2706 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2706 lpqOrder10Cert2706_semantic_valid) s

theorem lpqOrder10Cert2706_real_primal_bound (x : Fin lpqOrder10Cert2706.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2706 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2706 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2706 lpqOrder10Cert2706_valid x h

def lpqOrder10Cert2707 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7522,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 4, 2, 1, 3, 5, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 5, 3, 0, 4, 6, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 5, 1, 3, 1, 3, 6, 2, 0, 4, 2, 1, 3, 1, 3, 1, 2, 2, 4, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 2, 1, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 8, 7, 9, 3, 9, 0, 1, 3, 2, 3, 8, 9, 8, 9, 4, 0, 2, 1, 4, 4, 5, 6, 8, 9, 8, 5, 2, 1, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 2, 1, 8, 6, 8, 9, 8, 0, 2, 1, 8, 2, 8, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (0, 3), (5, 6), (5, 7), (5, 9), (7, 8)],
  weights := [25, 25, 25, 49, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((24 : ℚ) / (1 : ℚ))), (5, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2707_valid : lpqSparseCertificateCheck lpqOrder10Cert2707 = true := by
  decide +kernel

theorem lpqOrder10Cert2707_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2707 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2707_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2707.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2707 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2707 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2707 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2707 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2707 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2707 lpqOrder10Cert2707_semantic_valid) s

theorem lpqOrder10Cert2707_real_primal_bound (x : Fin lpqOrder10Cert2707.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2707 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2707 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2707 lpqOrder10Cert2707_valid x h

def lpqOrder10Cert2708 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7523,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 4, 2, 1, 3, 1, 3, 1, 2, 2, 4, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 9, 8, 0, 2, 1, 0, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 9, 7, 9, 3, 9, 0, 1, 3, 0, 3, 8, 9, 8, 9, 4, 0, 2, 1, 4, 4, 5, 9, 8, 9, 8, 5, 2, 1, 0, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 2, 1, 8, 9, 8, 9, 8, 0, 2, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7), (7, 8)],
  weights := [25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2708_valid : lpqSparseCertificateCheck lpqOrder10Cert2708 = true := by
  decide +kernel

theorem lpqOrder10Cert2708_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2708 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2708_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2708.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2708 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2708 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2708 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2708 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2708 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2708 lpqOrder10Cert2708_semantic_valid) s

theorem lpqOrder10Cert2708_real_primal_bound (x : Fin lpqOrder10Cert2708.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2708 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2708 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2708 lpqOrder10Cert2708_valid x h

def lpqOrder10Cert2709 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7548,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 4, 2, 3, 1, 3, 1, 4, 2, 2, 4, 0, 6, 3, 3, 1, 5, 2, 4, 4, 2, 6, 0, 3, 3, 5, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 5, 2, 2, 0, 4, 1, 3, 3, 1, 5, 1, 2, 2, 4, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 0, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 8, 9, 0, 3, 2, 3, 6, 8, 8, 7, 4, 9, 1, 2, 4, 0, 9, 6, 7, 9, 8, 5, 0, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 9, 1, 2, 8, 0, 9, 6, 7, 9, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (1, 3), (1, 5), (2, 5), (3, 4), (4, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25],
  dualCuts := [(139, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(5, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2709_valid : lpqSparseCertificateCheck lpqOrder10Cert2709 = true := by
  decide +kernel

theorem lpqOrder10Cert2709_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2709 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2709_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2709.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2709 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2709 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2709 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2709 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2709 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2709 lpqOrder10Cert2709_semantic_valid) s

theorem lpqOrder10Cert2709_real_primal_bound (x : Fin lpqOrder10Cert2709.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2709 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2709 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2709 lpqOrder10Cert2709_valid x h

def lpqOrder10Cert2710 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7551,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 9, 7, 9, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 2, 8, 7, 6, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 8, 9, 9, 9, 0, 2, 3, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2710_valid : lpqSparseCertificateCheck lpqOrder10Cert2710 = true := by
  decide +kernel

theorem lpqOrder10Cert2710_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2710 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2710_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2710.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2710 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2710 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2710 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2710 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2710 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2710 lpqOrder10Cert2710_semantic_valid) s

theorem lpqOrder10Cert2710_real_primal_bound (x : Fin lpqOrder10Cert2710.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2710 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2710 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2710 lpqOrder10Cert2710_valid x h

def lpqOrder10Cert2711 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7552,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 9, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 9, 7, 9, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 9, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 9, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2711_valid : lpqSparseCertificateCheck lpqOrder10Cert2711 = true := by
  decide +kernel

theorem lpqOrder10Cert2711_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2711 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2711_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2711.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2711 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2711 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2711 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2711 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2711 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2711 lpqOrder10Cert2711_semantic_valid) s

theorem lpqOrder10Cert2711_real_primal_bound (x : Fin lpqOrder10Cert2711.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2711 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2711 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2711 lpqOrder10Cert2711_valid x h

def lpqOrder10Cert2712 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7559,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 5, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 3, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 7, 9, 0, 0, 2, 1, 0, 6, 1, 8, 7, 8, 0, 1, 2, 1, 0, 9, 8, 2, 7, 8, 0, 1, 2, 2, 2, 9, 8, 7, 3, 8, 0, 1, 3, 2, 2, 9, 8, 8, 7, 4, 0, 1, 2, 4, 4, 5, 6, 9, 7, 9, 5, 0, 2, 1, 0, 6, 6, 9, 7, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 7, 8, 0, 1, 2, 8, 2, 9, 6, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2712_valid : lpqSparseCertificateCheck lpqOrder10Cert2712 = true := by
  decide +kernel

theorem lpqOrder10Cert2712_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2712 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2712_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2712.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2712 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2712 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2712 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2712 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2712 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2712 lpqOrder10Cert2712_semantic_valid) s

theorem lpqOrder10Cert2712_real_primal_bound (x : Fin lpqOrder10Cert2712.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2712 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2712 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2712 lpqOrder10Cert2712_valid x h

def lpqOrder10Cert2713 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7560,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 4, 1, 3, 3, 1, 3, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 3, 3, 3, 1, 1, 5, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 2, 3, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 2, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 3, 8, 6, 9, 9, 4, 0, 2, 3, 2, 4, 5, 6, 8, 8, 9, 5, 2, 3, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 2, 2, 8, 7, 6, 7, 9, 0, 1, 7, 3, 3, 8, 6, 8, 8, 9, 0, 2, 3, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 1), (0, 4), (1, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2713_valid : lpqSparseCertificateCheck lpqOrder10Cert2713 = true := by
  decide +kernel

theorem lpqOrder10Cert2713_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2713 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2713_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2713.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2713 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2713 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2713 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2713 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2713 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2713 lpqOrder10Cert2713_semantic_valid) s

theorem lpqOrder10Cert2713_real_primal_bound (x : Fin lpqOrder10Cert2713.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2713 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2713 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2713 lpqOrder10Cert2713_valid x h

def lpqOrder10Cert2714 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7562,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 1, 3, 3, 1, 3, 2, 0, 2, 2, 4, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 4, 2, 2, 0, 5, 3, 3, 3, 1, 1, 3, 3, 3, 5, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 9, 0, 1, 1, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 1, 2, 8, 6, 2, 8, 9, 0, 2, 1, 2, 2, 8, 7, 8, 3, 9, 0, 1, 3, 3, 3, 8, 6, 9, 9, 4, 0, 2, 3, 2, 4, 5, 8, 8, 8, 9, 5, 1, 1, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 1, 2, 8, 7, 6, 7, 9, 0, 1, 7, 1, 3, 8, 8, 8, 8, 9, 0, 1, 1, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 4), (1, 4), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2714_valid : lpqSparseCertificateCheck lpqOrder10Cert2714 = true := by
  decide +kernel

theorem lpqOrder10Cert2714_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2714 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2714_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2714.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2714 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2714 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2714 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2714 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2714 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2714 lpqOrder10Cert2714_semantic_valid) s

theorem lpqOrder10Cert2714_real_primal_bound (x : Fin lpqOrder10Cert2714.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2714 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2714 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2714 lpqOrder10Cert2714_valid x h

def lpqOrder10Cert2715 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7564,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (2, 9), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 3, 3, 1, 3, 2, 0, 2, 2, 2, 3, 1, 1, 1, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 8, 8, 7, 8, 0, 1, 1, 0, 2, 8, 1, 6, 7, 8, 0, 1, 1, 1, 2, 8, 6, 2, 9, 8, 0, 2, 1, 2, 2, 8, 7, 9, 3, 9, 0, 1, 3, 1, 3, 8, 8, 8, 9, 4, 0, 1, 1, 4, 4, 5, 8, 8, 7, 8, 5, 1, 1, 0, 2, 8, 6, 6, 7, 8, 0, 6, 1, 1, 2, 8, 7, 6, 7, 8, 0, 1, 7, 1, 3, 8, 8, 8, 7, 8, 0, 1, 1, 8, 2, 8, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 3), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2715_valid : lpqSparseCertificateCheck lpqOrder10Cert2715 = true := by
  decide +kernel

theorem lpqOrder10Cert2715_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2715 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2715_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2715.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2715 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2715 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2715 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2715 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2715 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2715 lpqOrder10Cert2715_semantic_valid) s

theorem lpqOrder10Cert2715_real_primal_bound (x : Fin lpqOrder10Cert2715.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2715 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2715 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2715 lpqOrder10Cert2715_valid x h

def lpqOrder10Cert2716 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7565,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 3, 1, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 0, 2, 3, 2, 0, 9, 1, 6, 7, 8, 0, 1, 1, 2, 2, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 9, 7, 8, 3, 8, 0, 1, 3, 3, 3, 9, 6, 8, 8, 4, 0, 2, 3, 4, 4, 5, 6, 9, 9, 9, 5, 2, 3, 2, 0, 9, 6, 6, 7, 8, 0, 6, 1, 2, 2, 9, 7, 6, 7, 8, 0, 1, 7, 3, 3, 9, 6, 8, 8, 8, 0, 2, 3, 8, 2, 9, 6, 9, 9, 9, 0, 2, 3, 2, 9],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2716_valid : lpqSparseCertificateCheck lpqOrder10Cert2716 = true := by
  decide +kernel

theorem lpqOrder10Cert2716_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2716 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2716_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2716.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2716 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2716 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2716 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2716 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2716 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2716 lpqOrder10Cert2716_semantic_valid) s

theorem lpqOrder10Cert2716_real_primal_bound (x : Fin lpqOrder10Cert2716.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2716 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2716 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2716 lpqOrder10Cert2716_valid x h

def lpqOrder10Cert2717 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7567,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 2, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 9, 7, 8, 3, 8, 0, 1, 3, 3, 3, 9, 9, 8, 8, 4, 0, 2, 3, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 2, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 9, 6, 8, 8, 8, 0, 2, 3, 8, 2, 9, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2717_valid : lpqSparseCertificateCheck lpqOrder10Cert2717 = true := by
  decide +kernel

theorem lpqOrder10Cert2717_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2717 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2717_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2717.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2717 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2717 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2717 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2717 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2717 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2717 lpqOrder10Cert2717_semantic_valid) s

theorem lpqOrder10Cert2717_real_primal_bound (x : Fin lpqOrder10Cert2717.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2717 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2717 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2717 lpqOrder10Cert2717_valid x h

def lpqOrder10Cert2718 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7571,
  edges := [(0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 7), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 3, 1, 1, 2, 0, 4, 4, 6, 4, 1, 5, 3, 3, 2, 4, 0, 2, 2, 2, 3, 1, 1, 3, 2, 4, 2, 0, 2, 2, 3, 1, 3, 1, 4, 6, 2, 2, 0, 4, 5, 1, 3, 3, 2, 4, 2, 2, 4, 0, 3, 3, 1, 1, 1, 1, 3, 3, 5, 3, 0, 4, 2, 2, 3, 5, 1, 1, 1, 3, 4, 0, 2, 2, 1, 3, 1, 3, 3, 1, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 7, 8, 0, 2, 0, 0, 6, 1, 8, 9, 7, 8, 1, 2, 0, 0, 8, 6, 2, 7, 7, 8, 0, 2, 2, 3, 9, 6, 7, 3, 7, 9, 0, 3, 2, 3, 8, 6, 7, 7, 4, 8, 0, 4, 2, 3, 8, 6, 8, 9, 7, 5, 0, 2, 5, 5, 6, 6, 8, 9, 7, 8, 6, 2, 0, 0, 8, 6, 7, 7, 7, 8, 0, 7, 2, 3, 8, 6, 8, 9, 7, 8, 0, 2, 8, 0, 9, 6, 8, 9, 7, 9, 0, 3, 0, 9],
  demands := [(0, 4), (1, 2), (1, 3), (1, 4), (1, 5), (4, 5), (6, 7)],
  weights := [25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(8, ((49 : ℚ) / (2 : ℚ))), (33, ((49 : ℚ) / (2 : ℚ))), (41, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2718_valid : lpqSparseCertificateCheck lpqOrder10Cert2718 = true := by
  decide +kernel

theorem lpqOrder10Cert2718_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2718 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2718_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2718.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2718 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2718 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2718 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2718 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2718 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2718 lpqOrder10Cert2718_semantic_valid) s

theorem lpqOrder10Cert2718_real_primal_bound (x : Fin lpqOrder10Cert2718.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2718 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2718 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2718 lpqOrder10Cert2718_valid x h

def lpqOrder10Cert2719 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7574,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 1, 4, 0, 2, 2, 4, 5, 1, 1, 3, 3, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 2, 3, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 2, 2, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 6, 8, 8, 4, 0, 2, 3, 4, 4, 5, 6, 8, 8, 8, 5, 2, 3, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 2, 2, 8, 7, 6, 7, 8, 0, 1, 7, 3, 3, 8, 6, 8, 8, 8, 0, 2, 3, 8, 0, 9, 6, 9, 9, 9, 0, 2, 3, 0, 9],
  demands := [(0, 1), (1, 4), (5, 6), (5, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(97, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2719_valid : lpqSparseCertificateCheck lpqOrder10Cert2719 = true := by
  decide +kernel

theorem lpqOrder10Cert2719_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2719 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2719_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2719.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2719 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2719 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2719 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2719 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2719 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2719 lpqOrder10Cert2719_semantic_valid) s

theorem lpqOrder10Cert2719_real_primal_bound (x : Fin lpqOrder10Cert2719.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2719 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2719 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2719 lpqOrder10Cert2719_valid x h

def lpqOrder10Cert2720 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7575,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 8, 8, 8, 0, 2, 3, 0, 0, 9, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 2, 3, 4, 4, 5, 9, 8, 8, 8, 5, 2, 3, 0, 0, 9, 6, 6, 7, 9, 0, 6, 1, 2, 1, 9, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 9, 8, 8, 8, 0, 2, 3, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2720_valid : lpqSparseCertificateCheck lpqOrder10Cert2720 = true := by
  decide +kernel

theorem lpqOrder10Cert2720_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2720 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2720_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2720.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2720 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2720 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2720 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2720 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2720 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2720 lpqOrder10Cert2720_semantic_valid) s

theorem lpqOrder10Cert2720_real_primal_bound (x : Fin lpqOrder10Cert2720.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2720 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2720 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2720 lpqOrder10Cert2720_valid x h

def lpqOrder10Cert2721 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7578,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 4, 2, 2, 2, 1, 3, 3, 1, 3, 4, 0, 2, 2, 2, 5, 1, 1, 3, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 5, 3, 3, 3, 0, 4, 4, 2, 4, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 1, 1, 1, 1, 4, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 2, 3, 0, 2, 8, 1, 6, 7, 9, 0, 1, 1, 2, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 9, 8, 8, 4, 0, 2, 3, 4, 4, 5, 6, 8, 8, 8, 5, 2, 3, 0, 2, 8, 6, 6, 7, 9, 0, 6, 1, 2, 1, 8, 7, 6, 7, 9, 0, 1, 7, 3, 1, 8, 6, 8, 8, 8, 0, 2, 3, 8, 2, 8, 9, 9, 9, 9, 0, 1, 1, 2, 9],
  demands := [(0, 1), (5, 6), (5, 7), (5, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2721_valid : lpqSparseCertificateCheck lpqOrder10Cert2721 = true := by
  decide +kernel

theorem lpqOrder10Cert2721_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2721 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2721_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2721.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2721 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2721 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2721 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2721 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2721 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2721 lpqOrder10Cert2721_semantic_valid) s

theorem lpqOrder10Cert2721_real_primal_bound (x : Fin lpqOrder10Cert2721.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2721 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2721 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2721 lpqOrder10Cert2721_valid x h

def lpqOrder10Cert2722 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7579,
  edges := [(0, 5), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 4, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 9, 9, 9, 9, 0, 1, 1, 1, 0, 9, 1, 6, 7, 8, 0, 1, 1, 1, 1, 9, 6, 2, 8, 8, 0, 2, 1, 2, 2, 9, 7, 8, 3, 8, 0, 1, 3, 3, 3, 9, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 9, 9, 9, 9, 5, 1, 1, 1, 0, 9, 6, 6, 7, 8, 0, 6, 1, 1, 1, 9, 7, 6, 7, 8, 0, 1, 7, 1, 1, 9, 8, 8, 8, 8, 0, 1, 1, 8, 1, 9, 9, 9, 9, 9, 0, 1, 1, 1, 9],
  demands := [(5, 6), (5, 7), (5, 8)],
  weights := [25, 25, 25],
  dualCuts := [(495, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2722_valid : lpqSparseCertificateCheck lpqOrder10Cert2722 = true := by
  decide +kernel

theorem lpqOrder10Cert2722_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2722 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2722_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2722.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2722 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2722 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2722 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2722 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2722 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2722 lpqOrder10Cert2722_semantic_valid) s

theorem lpqOrder10Cert2722_real_primal_bound (x : Fin lpqOrder10Cert2722.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2722 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2722 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2722 lpqOrder10Cert2722_valid x h

def lpqOrder10Cert2723 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7581,
  edges := [(0, 5), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 6), (2, 8), (2, 9), (3, 7), (3, 8), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 1, 1, 1, 2, 2, 0, 2, 2, 3, 1, 3, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 4, 4, 2, 2, 3, 1, 1, 3, 3, 4, 0, 2, 2, 2, 3, 1, 3, 1, 3, 4, 2, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 8, 8, 8, 0, 1, 1, 0, 0, 8, 1, 6, 7, 8, 0, 1, 1, 1, 1, 8, 6, 2, 8, 8, 0, 2, 1, 2, 2, 8, 7, 8, 3, 8, 0, 1, 3, 3, 3, 8, 8, 8, 8, 4, 0, 1, 1, 4, 4, 5, 8, 8, 8, 8, 5, 1, 1, 0, 0, 8, 6, 6, 7, 8, 0, 6, 1, 1, 1, 8, 7, 6, 7, 8, 0, 1, 7, 1, 1, 8, 8, 8, 8, 8, 0, 1, 1, 8, 0, 9, 9, 9, 9, 9, 0, 1, 1, 0, 9],
  demands := [(5, 6), (5, 7)],
  weights := [25, 25],
  dualCuts := [(16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2723_valid : lpqSparseCertificateCheck lpqOrder10Cert2723 = true := by
  decide +kernel

theorem lpqOrder10Cert2723_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2723 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2723_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2723.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2723 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2723 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2723 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2723 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2723 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2723 lpqOrder10Cert2723_semantic_valid) s

theorem lpqOrder10Cert2723_real_primal_bound (x : Fin lpqOrder10Cert2723.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2723 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2723 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2723 lpqOrder10Cert2723_valid x h

def lpqOrder10Cert2724 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7610,
  edges := [(0, 5), (0, 6), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 2, 2, 0, 2, 5, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 3, 1, 1, 1, 1, 4, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 9, 8, 9, 0, 0, 2, 1, 0, 6, 1, 8, 8, 8, 0, 1, 2, 1, 0, 9, 8, 2, 7, 8, 0, 1, 2, 2, 2, 9, 8, 7, 3, 8, 0, 1, 3, 3, 2, 9, 8, 8, 8, 4, 0, 1, 2, 4, 4, 5, 6, 9, 8, 9, 5, 0, 2, 1, 0, 6, 6, 9, 8, 9, 0, 6, 2, 1, 0, 9, 8, 7, 7, 8, 0, 1, 7, 2, 2, 6, 8, 8, 8, 8, 0, 1, 2, 8, 2, 9, 6, 9, 7, 9, 0, 0, 2, 2, 9],
  demands := [(0, 3), (5, 7), (5, 8), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(462, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2724_valid : lpqSparseCertificateCheck lpqOrder10Cert2724 = true := by
  decide +kernel

theorem lpqOrder10Cert2724_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2724 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2724_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2724.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2724 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2724 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2724 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2724 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2724 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2724 lpqOrder10Cert2724_semantic_valid) s

theorem lpqOrder10Cert2724_real_primal_bound (x : Fin lpqOrder10Cert2724.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2724 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2724 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2724 lpqOrder10Cert2724_valid x h

def lpqOrder10Cert2725 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7618,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 7), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 2, 1, 1, 3, 1, 2, 0, 2, 4, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 4, 2, 0, 4, 4, 3, 1, 3, 3, 4, 2, 2, 4, 0, 4, 3, 3, 1, 3, 2, 2, 4, 4, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 1, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 1, 3, 2, 2, 0, 2, 1, 1, 3, 3, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 7, 8, 9, 0, 0, 1, 0, 6, 1, 8, 7, 8, 9, 1, 0, 1, 1, 7, 8, 2, 7, 8, 9, 0, 2, 2, 0, 7, 6, 7, 3, 8, 9, 0, 3, 2, 0, 6, 8, 8, 7, 4, 9, 1, 2, 4, 1, 9, 9, 7, 7, 8, 5, 0, 0, 1, 5, 6, 6, 7, 7, 8, 9, 6, 0, 1, 0, 7, 6, 7, 7, 8, 9, 0, 7, 2, 0, 6, 8, 8, 7, 8, 9, 1, 2, 8, 1, 9, 9, 7, 7, 8, 9, 0, 0, 1, 9],
  demands := [(0, 4), (1, 3), (2, 5), (3, 4), (3, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (8, ((25 : ℚ) / (2 : ℚ))), (206, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [(2, ((25 : ℚ) / (2 : ℚ)))],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert2725_valid : lpqSparseCertificateCheck lpqOrder10Cert2725 = true := by
  decide +kernel

theorem lpqOrder10Cert2725_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2725 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2725_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2725.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2725 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2725 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2725 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2725 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2725 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2725 lpqOrder10Cert2725_semantic_valid) s

theorem lpqOrder10Cert2725_real_primal_bound (x : Fin lpqOrder10Cert2725.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2725 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2725 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2725 lpqOrder10Cert2725_valid x h

def lpqOrder10Cert2726 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7623,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 4, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 3, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 0, 7, 7, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 6, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 6, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(1, 5), (2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2726_valid : lpqSparseCertificateCheck lpqOrder10Cert2726 = true := by
  decide +kernel

theorem lpqOrder10Cert2726_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2726 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2726_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2726.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2726 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2726 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2726 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2726 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2726 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2726 lpqOrder10Cert2726_semantic_valid) s

theorem lpqOrder10Cert2726_real_primal_bound (x : Fin lpqOrder10Cert2726.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2726 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2726 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2726 lpqOrder10Cert2726_valid x h

def lpqOrder10Cert2727 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7625,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 4, 4, 4, 3, 1, 5, 3, 3, 2, 4, 0, 2, 2, 3, 3, 1, 1, 1, 2, 4, 2, 0, 2, 3, 3, 1, 1, 3, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 5, 1, 1, 3, 4, 4, 0, 2, 2, 1, 3, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 8, 8, 8, 0, 1, 2, 0, 0, 8, 6, 2, 7, 8, 0, 0, 2, 2, 2, 8, 6, 7, 3, 8, 0, 0, 3, 3, 2, 8, 6, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 6, 7, 7, 8, 0, 0, 7, 2, 2, 8, 6, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2727_valid : lpqSparseCertificateCheck lpqOrder10Cert2727 = true := by
  decide +kernel

theorem lpqOrder10Cert2727_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2727 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2727_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2727.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2727 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2727 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2727 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2727 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2727 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2727 lpqOrder10Cert2727_semantic_valid) s

theorem lpqOrder10Cert2727_real_primal_bound (x : Fin lpqOrder10Cert2727.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2727 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2727 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2727 lpqOrder10Cert2727_valid x h

def lpqOrder10Cert2728 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7626,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 4, 4, 2, 0, 4, 5, 5, 1, 3, 3, 2, 2, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 5, 3, 0, 2, 4, 2, 2, 1, 1, 3, 5, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 7, 8, 0, 0, 2, 0, 0, 6, 1, 8, 7, 8, 0, 1, 2, 1, 0, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 8, 0, 0, 3, 2, 2, 8, 8, 8, 7, 4, 0, 0, 2, 4, 4, 5, 6, 8, 7, 8, 5, 0, 2, 0, 0, 6, 6, 8, 7, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 7, 8, 0, 0, 2, 8, 0, 9, 6, 9, 7, 9, 0, 0, 2, 0, 9],
  demands := [(0, 3), (1, 3), (3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(68, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2728_valid : lpqSparseCertificateCheck lpqOrder10Cert2728 = true := by
  decide +kernel

theorem lpqOrder10Cert2728_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2728 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2728_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2728.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2728 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2728 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2728 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2728 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2728 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2728 lpqOrder10Cert2728_semantic_valid) s

theorem lpqOrder10Cert2728_real_primal_bound (x : Fin lpqOrder10Cert2728.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2728 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2728 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2728 lpqOrder10Cert2728_valid x h

def lpqOrder10Cert2729 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7627,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 4, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 4, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 9, 0, 0, 2, 0, 0, 6, 1, 8, 8, 9, 0, 1, 2, 1, 0, 8, 8, 2, 7, 9, 0, 0, 2, 2, 2, 8, 8, 7, 3, 9, 0, 0, 3, 3, 2, 9, 6, 9, 8, 4, 0, 0, 2, 0, 4, 5, 6, 8, 8, 9, 5, 0, 2, 0, 0, 6, 6, 8, 8, 9, 0, 6, 2, 0, 0, 8, 8, 7, 7, 9, 0, 0, 7, 2, 2, 8, 8, 8, 8, 9, 0, 0, 2, 8, 0, 9, 6, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(1, 4), (3, 4), (5, 7), (6, 7)],
  weights := [25, 25, 25, 25],
  dualCuts := [(72, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2729_valid : lpqSparseCertificateCheck lpqOrder10Cert2729 = true := by
  decide +kernel

theorem lpqOrder10Cert2729_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2729 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2729_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2729.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2729 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2729 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2729 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2729 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2729 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2729 lpqOrder10Cert2729_semantic_valid) s

theorem lpqOrder10Cert2729_real_primal_bound (x : Fin lpqOrder10Cert2729.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2729 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2729 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2729 lpqOrder10Cert2729_valid x h

def lpqOrder10Cert2730 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7628,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 4, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 3, 2, 4, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 3, 1, 2, 2, 2, 0, 2, 1, 3, 3, 1, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 0, 0, 2, 0, 0, 6, 1, 8, 9, 8, 0, 1, 2, 1, 0, 8, 8, 2, 7, 8, 0, 0, 2, 2, 3, 9, 8, 7, 3, 9, 0, 0, 3, 2, 3, 8, 8, 8, 9, 4, 0, 0, 2, 4, 4, 5, 6, 8, 9, 8, 5, 0, 2, 0, 0, 6, 6, 8, 9, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 3, 8, 8, 8, 9, 8, 0, 0, 2, 8, 0, 9, 6, 8, 9, 9, 0, 0, 3, 0, 9],
  demands := [(1, 3), (5, 7), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(70, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2730_valid : lpqSparseCertificateCheck lpqOrder10Cert2730 = true := by
  decide +kernel

theorem lpqOrder10Cert2730_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2730 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2730_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2730.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2730 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2730 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2730 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2730 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2730 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2730 lpqOrder10Cert2730_semantic_valid) s

theorem lpqOrder10Cert2730_real_primal_bound (x : Fin lpqOrder10Cert2730.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2730 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2730 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2730 lpqOrder10Cert2730_valid x h

def lpqOrder10Cert2731 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7629,
  edges := [(0, 5), (0, 6), (0, 8), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 1, 3, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 1, 3, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 3, 3, 1, 1, 3, 4, 4, 0, 2, 2, 1, 1, 1, 1, 1, 2, 2, 2, 0, 2, 1, 3, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 0, 0, 2, 0, 0, 6, 1, 8, 8, 8, 0, 1, 2, 1, 0, 8, 8, 2, 7, 8, 0, 0, 2, 2, 2, 8, 8, 7, 3, 8, 0, 0, 3, 3, 2, 8, 8, 8, 8, 4, 0, 0, 2, 4, 4, 5, 6, 8, 8, 8, 5, 0, 2, 0, 0, 6, 6, 8, 8, 8, 0, 6, 2, 0, 0, 8, 8, 7, 7, 8, 0, 0, 7, 2, 2, 8, 8, 8, 8, 8, 0, 0, 2, 8, 0, 9, 6, 9, 8, 9, 0, 0, 2, 0, 9],
  demands := [(5, 7), (6, 7)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2731_valid : lpqSparseCertificateCheck lpqOrder10Cert2731 = true := by
  decide +kernel

theorem lpqOrder10Cert2731_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2731 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2731_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2731.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2731 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2731 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2731 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2731 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2731 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2731 lpqOrder10Cert2731_semantic_valid) s

theorem lpqOrder10Cert2731_real_primal_bound (x : Fin lpqOrder10Cert2731.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2731 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2731 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2731 lpqOrder10Cert2731_valid x h

def lpqOrder10Cert2732 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7655,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 4, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 4, 2, 2, 2, 0, 3, 2, 2, 2, 2, 1, 1, 1, 1, 3, 0],
  parents := [0, 8, 8, 8, 9, 0, 9, 9, 0, 5, 8, 1, 6, 7, 9, 9, 1, 1, 1, 6, 8, 6, 2, 8, 9, 9, 2, 1, 2, 6, 8, 7, 8, 3, 9, 9, 1, 3, 3, 7, 5, 6, 6, 7, 4, 9, 9, 9, 0, 4, 5, 8, 8, 8, 9, 5, 9, 9, 0, 5, 8, 6, 6, 7, 9, 9, 6, 1, 1, 6, 8, 7, 6, 7, 9, 9, 1, 7, 1, 7, 8, 8, 8, 8, 9, 0, 1, 1, 8, 5, 5, 6, 6, 7, 9, 9, 9, 9, 0, 9],
  demands := [(4, 8)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2732_valid : lpqSparseCertificateCheck lpqOrder10Cert2732 = true := by
  decide +kernel

theorem lpqOrder10Cert2732_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2732 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2732_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2732.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2732 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2732 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2732 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2732 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2732 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2732 lpqOrder10Cert2732_semantic_valid) s

theorem lpqOrder10Cert2732_real_primal_bound (x : Fin lpqOrder10Cert2732.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2732 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2732 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2732 lpqOrder10Cert2732_valid x h

def lpqOrder10Cert2733 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7659,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 3, 3, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 2, 2, 4, 2, 4, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 1, 1, 3, 1, 3, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 0, 6, 1, 7, 8, 8, 9, 1, 1, 1, 1, 7, 7, 2, 8, 8, 9, 0, 2, 0, 0, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 0, 9, 9, 7, 9, 8, 5, 0, 0, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 0, 7, 7, 7, 8, 8, 9, 0, 7, 0, 0, 8, 8, 7, 8, 8, 9, 0, 0, 8, 0, 9, 9, 7, 9, 8, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5), (4, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(3, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2733_valid : lpqSparseCertificateCheck lpqOrder10Cert2733 = true := by
  decide +kernel

theorem lpqOrder10Cert2733_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2733 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2733_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2733.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2733 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2733 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2733 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2733 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2733 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2733 lpqOrder10Cert2733_semantic_valid) s

theorem lpqOrder10Cert2733_real_primal_bound (x : Fin lpqOrder10Cert2733.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2733 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2733 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2733 lpqOrder10Cert2733_valid x h

def lpqOrder10Cert2734 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7661,
  edges := [(0, 5), (0, 8), (1, 6), (1, 7), (1, 8), (2, 6), (2, 8), (3, 7), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 3, 1, 3, 3, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 2, 3, 3, 1, 3, 1, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 1, 3, 3, 3, 2, 0, 2, 2, 2, 1, 3, 1, 1, 3, 2, 2, 0, 2, 2, 1, 3, 1, 3, 1, 2, 2, 2, 0, 2, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 8, 8, 8, 9, 0, 9, 9, 0, 5, 8, 1, 6, 7, 9, 9, 1, 1, 1, 6, 8, 6, 2, 8, 9, 9, 2, 1, 2, 6, 8, 7, 8, 3, 9, 9, 1, 3, 3, 7, 5, 6, 6, 7, 4, 9, 9, 9, 9, 4, 5, 8, 8, 8, 9, 5, 9, 9, 0, 5, 8, 6, 6, 7, 9, 9, 6, 1, 1, 6, 8, 7, 6, 7, 9, 9, 1, 7, 1, 7, 8, 8, 8, 8, 9, 0, 1, 1, 8, 8, 5, 6, 6, 7, 9, 9, 9, 9, 9, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2734_valid : lpqSparseCertificateCheck lpqOrder10Cert2734 = true := by
  decide +kernel

theorem lpqOrder10Cert2734_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2734 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2734_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2734.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2734 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2734 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2734 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2734 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2734 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2734 lpqOrder10Cert2734_semantic_valid) s

theorem lpqOrder10Cert2734_real_primal_bound (x : Fin lpqOrder10Cert2734.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2734 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2734 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2734 lpqOrder10Cert2734_valid x h

def lpqOrder10Cert2735 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 7663,
  edges := [(0, 5), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 7), (3, 8), (4, 9)],
  sideColors := [0, 0, 0, 0, 0, 1, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 1, 3, 1, 1, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0, 2, 2, 3, 3, 1, 1, 1, 2, 2, 2, 0, 4, 3, 3, 1, 1, 3, 2, 2, 2, 4, 0, 3, 3, 3, 3, 1, 1, 3, 3, 3, 3, 0, 4, 2, 2, 2, 3, 1, 3, 3, 3, 4, 0, 4, 2, 2, 1, 3, 1, 1, 3, 2, 4, 0, 2, 2, 1, 1, 1, 1, 3, 2, 2, 2, 0, 2, 1, 1, 1, 3, 1, 2, 2, 2, 2, 0],
  parents := [0, 8, 7, 7, 9, 0, 1, 0, 0, 0, 8, 1, 8, 8, 9, 0, 1, 0, 1, 1, 7, 8, 2, 7, 9, 0, 1, 2, 2, 2, 7, 8, 7, 3, 9, 0, 1, 3, 3, 0, 9, 9, 9, 7, 4, 0, 1, 0, 0, 4, 5, 8, 7, 7, 9, 5, 1, 0, 0, 0, 8, 6, 8, 8, 9, 0, 6, 0, 1, 1, 7, 8, 7, 7, 9, 0, 1, 7, 0, 0, 8, 8, 8, 8, 9, 0, 1, 0, 8, 0, 9, 9, 9, 7, 9, 0, 1, 0, 0, 9],
  demands := [(3, 4), (5, 6), (6, 7)],
  weights := [25, 25, 25],
  dualCuts := [(32, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert2735_valid : lpqSparseCertificateCheck lpqOrder10Cert2735 = true := by
  decide +kernel

theorem lpqOrder10Cert2735_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert2735 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert2735_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert2735.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2735 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert2735 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert2735 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert2735 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert2735 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert2735 lpqOrder10Cert2735_semantic_valid) s

theorem lpqOrder10Cert2735_real_primal_bound (x : Fin lpqOrder10Cert2735.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert2735 x) :
    lpqSparsePrimalObjective lpqOrder10Cert2735 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert2735 lpqOrder10Cert2735_valid x h

end Erdos23
