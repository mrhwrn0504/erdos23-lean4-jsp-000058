module
public import Erdos23.LPQSparseCertificateCommon
public import Erdos23.LPQSparseCertificateSoundness
public section
namespace Erdos23

def lpqOrder10Cert0912 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2715,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 4, 4, 4, 4, 1, 1, 5, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 3, 5, 1, 1, 1, 1, 4, 4, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 0, 2, 0, 6, 1, 9, 9, 9, 9, 1, 1, 2, 0, 9, 6, 2, 8, 8, 8, 0, 0, 2, 2, 9, 6, 8, 3, 8, 8, 0, 0, 3, 3, 9, 6, 8, 8, 4, 8, 0, 0, 4, 4, 9, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 9, 9, 9, 9, 6, 0, 2, 0, 7, 7, 9, 9, 9, 9, 0, 7, 2, 0, 9, 6, 8, 8, 8, 8, 0, 0, 8, 2, 9, 6, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (6, 8), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0912_valid : lpqSparseCertificateCheck lpqOrder10Cert0912 = true := by
  decide +kernel

theorem lpqOrder10Cert0912_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0912 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0912_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0912.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0912 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0912 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0912 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0912 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0912 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0912 lpqOrder10Cert0912_semantic_valid) s

theorem lpqOrder10Cert0912_real_primal_bound (x : Fin lpqOrder10Cert0912.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0912 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0912 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0912 lpqOrder10Cert0912_valid x h

def lpqOrder10Cert0913 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2716,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 4, 2, 1, 1, 3, 3, 3, 3, 2, 0, 4, 2, 3, 3, 1, 1, 1, 1, 4, 4, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 9, 9, 9, 9, 0, 0, 2, 0, 6, 1, 9, 9, 9, 9, 1, 1, 2, 1, 9, 9, 2, 8, 8, 8, 0, 0, 2, 2, 9, 9, 8, 3, 8, 8, 0, 0, 3, 3, 9, 9, 8, 8, 4, 8, 0, 0, 4, 4, 9, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 9, 9, 9, 9, 6, 0, 2, 0, 7, 7, 9, 9, 9, 9, 0, 7, 2, 0, 9, 9, 8, 8, 8, 8, 0, 0, 8, 2, 9, 9, 9, 9, 9, 9, 0, 0, 2, 9],
  demands := [(6, 8), (7, 8)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0913_valid : lpqSparseCertificateCheck lpqOrder10Cert0913 = true := by
  decide +kernel

theorem lpqOrder10Cert0913_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0913 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0913_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0913.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0913 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0913 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0913 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0913 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0913 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0913 lpqOrder10Cert0913_semantic_valid) s

theorem lpqOrder10Cert0913_real_primal_bound (x : Fin lpqOrder10Cert0913.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0913 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0913 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0913 lpqOrder10Cert0913_valid x h

def lpqOrder10Cert0914 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2717,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 4, 1, 1, 1, 3, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 9, 0, 0, 0, 0, 6, 1, 8, 8, 8, 9, 1, 1, 1, 0, 8, 8, 2, 8, 8, 9, 0, 0, 2, 2, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 4, 9, 6, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 8, 8, 8, 9, 6, 0, 0, 0, 7, 7, 8, 8, 8, 9, 0, 7, 0, 0, 8, 8, 8, 8, 8, 9, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 5)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0914_valid : lpqSparseCertificateCheck lpqOrder10Cert0914 = true := by
  decide +kernel

theorem lpqOrder10Cert0914_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0914 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0914_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0914.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0914 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0914 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0914 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0914 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0914 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0914 lpqOrder10Cert0914_semantic_valid) s

theorem lpqOrder10Cert0914_real_primal_bound (x : Fin lpqOrder10Cert0914.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0914 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0914 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0914 lpqOrder10Cert0914_valid x h

def lpqOrder10Cert0915 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2718,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 4, 4, 4, 4, 1, 1, 3, 3, 2, 4, 0, 2, 2, 2, 3, 3, 1, 1, 2, 4, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 2, 2, 0, 2, 3, 3, 1, 1, 2, 4, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 3, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 1, 0, 0, 8, 6, 2, 8, 8, 8, 0, 0, 2, 2, 8, 6, 8, 3, 8, 8, 0, 0, 3, 3, 8, 6, 8, 8, 4, 8, 0, 0, 4, 4, 8, 6, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 8, 8, 8, 8, 6, 0, 0, 0, 7, 7, 8, 8, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 6, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(414, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0915_valid : lpqSparseCertificateCheck lpqOrder10Cert0915 = true := by
  decide +kernel

theorem lpqOrder10Cert0915_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0915 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0915_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0915.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0915 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0915 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0915 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0915 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0915 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0915 lpqOrder10Cert0915_semantic_valid) s

theorem lpqOrder10Cert0915_real_primal_bound (x : Fin lpqOrder10Cert0915.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0915 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0915 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0915 lpqOrder10Cert0915_valid x h

def lpqOrder10Cert0916 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2719,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 1, 6, 1, 9, 9, 9, 9, 1, 1, 0, 1, 8, 9, 2, 8, 8, 8, 0, 0, 2, 2, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 8, 8, 8, 8, 6, 0, 0, 1, 7, 7, 8, 8, 8, 8, 0, 7, 0, 1, 8, 6, 8, 8, 8, 8, 0, 0, 8, 2, 6, 9, 9, 9, 9, 9, 1, 1, 2, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0916_valid : lpqSparseCertificateCheck lpqOrder10Cert0916 = true := by
  decide +kernel

theorem lpqOrder10Cert0916_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0916 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0916_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0916.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0916 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0916 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0916 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0916 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0916 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0916 lpqOrder10Cert0916_semantic_valid) s

theorem lpqOrder10Cert0916_real_primal_bound (x : Fin lpqOrder10Cert0916.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0916 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0916 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0916 lpqOrder10Cert0916_valid x h

def lpqOrder10Cert0917 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2720,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 3, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 3, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 0, 6, 1, 9, 9, 9, 9, 1, 1, 0, 1, 8, 9, 2, 8, 8, 8, 0, 0, 2, 2, 8, 9, 8, 3, 8, 8, 0, 0, 3, 3, 8, 9, 8, 8, 4, 8, 0, 0, 4, 4, 8, 9, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 8, 8, 8, 8, 6, 0, 0, 0, 7, 7, 8, 8, 8, 8, 0, 7, 0, 0, 8, 6, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0917_valid : lpqSparseCertificateCheck lpqOrder10Cert0917 = true := by
  decide +kernel

theorem lpqOrder10Cert0917_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0917 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0917_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0917.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0917 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0917 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0917 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0917 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0917 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0917 lpqOrder10Cert0917_semantic_valid) s

theorem lpqOrder10Cert0917_real_primal_bound (x : Fin lpqOrder10Cert0917.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0917 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0917 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0917 lpqOrder10Cert0917_valid x h

def lpqOrder10Cert0918 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2724,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 7), (1, 8), (1, 9), (2, 8), (2, 9), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 2, 2, 2, 3, 3, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 1, 2, 2, 2, 2, 2, 0, 3, 3, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 1, 3, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 8, 8, 8, 8, 0, 0, 0, 0, 6, 1, 8, 8, 8, 8, 1, 1, 1, 1, 8, 8, 2, 8, 8, 8, 0, 0, 2, 2, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 4, 8, 8, 8, 8, 8, 5, 0, 0, 5, 5, 6, 6, 8, 8, 8, 8, 6, 0, 0, 0, 7, 7, 8, 8, 8, 8, 0, 7, 0, 0, 8, 8, 8, 8, 8, 8, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0918_valid : lpqSparseCertificateCheck lpqOrder10Cert0918 = true := by
  decide +kernel

theorem lpqOrder10Cert0918_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0918 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0918_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0918.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0918 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0918 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0918 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0918 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0918 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0918 lpqOrder10Cert0918_semantic_valid) s

theorem lpqOrder10Cert0918_real_primal_bound (x : Fin lpqOrder10Cert0918.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0918 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0918 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0918 lpqOrder10Cert0918_valid x h

def lpqOrder10Cert0919 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2732,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 4, 4, 4, 1, 3, 1, 3, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 2, 4, 4, 0, 2, 2, 3, 3, 5, 1, 2, 4, 4, 2, 0, 2, 3, 3, 5, 1, 2, 4, 4, 2, 2, 0, 3, 3, 5, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 5, 5, 5, 2, 2, 0, 4, 1, 3, 3, 1, 1, 1, 2, 2, 4, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 9, 9, 9, 1, 0, 1, 0, 7, 8, 2, 9, 9, 9, 0, 2, 2, 0, 9, 6, 7, 3, 9, 9, 0, 0, 1, 3, 9, 6, 7, 9, 4, 9, 0, 0, 1, 4, 9, 6, 7, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 9, 9, 9, 1, 2, 8, 0, 9, 6, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (8, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0919_valid : lpqSparseCertificateCheck lpqOrder10Cert0919 = true := by
  decide +kernel

theorem lpqOrder10Cert0919_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0919 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0919_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0919.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0919 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0919 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0919 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0919 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0919 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0919 lpqOrder10Cert0919_semantic_valid) s

theorem lpqOrder10Cert0919_real_primal_bound (x : Fin lpqOrder10Cert0919.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0919 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0919 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0919 lpqOrder10Cert0919_valid x h

def lpqOrder10Cert0920 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2733,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 9, 9, 9, 1, 0, 1, 1, 7, 8, 2, 9, 9, 9, 0, 2, 2, 0, 9, 9, 7, 3, 9, 9, 0, 0, 1, 3, 9, 9, 7, 9, 4, 9, 0, 0, 1, 4, 9, 9, 7, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 9, 9, 9, 1, 2, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0920_valid : lpqSparseCertificateCheck lpqOrder10Cert0920 = true := by
  decide +kernel

theorem lpqOrder10Cert0920_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0920 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0920_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0920.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0920 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0920 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0920 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0920 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0920 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0920 lpqOrder10Cert0920_semantic_valid) s

theorem lpqOrder10Cert0920_real_primal_bound (x : Fin lpqOrder10Cert0920.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0920 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0920 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0920 lpqOrder10Cert0920_valid x h

def lpqOrder10Cert0921 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2734,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 9, 9, 9, 1, 0, 1, 1, 7, 8, 2, 9, 9, 9, 0, 2, 2, 2, 9, 9, 9, 3, 9, 9, 0, 0, 1, 3, 9, 9, 9, 9, 4, 9, 0, 0, 1, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 9, 9, 9, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0921_valid : lpqSparseCertificateCheck lpqOrder10Cert0921 = true := by
  decide +kernel

theorem lpqOrder10Cert0921_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0921 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0921_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0921.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0921 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0921 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0921 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0921 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0921 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0921 lpqOrder10Cert0921_semantic_valid) s

theorem lpqOrder10Cert0921_real_primal_bound (x : Fin lpqOrder10Cert0921.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0921 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0921 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0921 lpqOrder10Cert0921_valid x h

def lpqOrder10Cert0922 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2740,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 4, 2, 4, 0, 2, 2, 3, 5, 3, 1, 4, 2, 4, 2, 0, 2, 3, 5, 3, 1, 4, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 5, 5, 5, 2, 0, 2, 4, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 1, 6, 1, 8, 9, 9, 9, 1, 0, 1, 1, 7, 8, 2, 9, 9, 9, 0, 2, 2, 1, 6, 9, 8, 3, 9, 9, 1, 0, 1, 3, 6, 9, 8, 9, 4, 9, 1, 0, 1, 4, 6, 9, 8, 9, 9, 5, 1, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 1, 7, 6, 7, 9, 9, 9, 0, 7, 0, 1, 8, 8, 8, 9, 9, 9, 0, 0, 8, 1, 6, 9, 8, 9, 9, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 3), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0922_valid : lpqSparseCertificateCheck lpqOrder10Cert0922 = true := by
  decide +kernel

theorem lpqOrder10Cert0922_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0922 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0922_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0922.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0922 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0922 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0922 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0922 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0922 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0922 lpqOrder10Cert0922_semantic_valid) s

theorem lpqOrder10Cert0922_real_primal_bound (x : Fin lpqOrder10Cert0922.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0922 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0922 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0922 lpqOrder10Cert0922_valid x h

def lpqOrder10Cert0923 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2741,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 4, 4, 4, 3, 1, 1, 3, 2, 2, 4, 0, 2, 2, 3, 3, 3, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 0, 6, 1, 8, 9, 9, 9, 1, 0, 1, 1, 7, 8, 2, 9, 9, 9, 0, 2, 2, 0, 9, 9, 7, 3, 9, 9, 0, 0, 0, 3, 9, 9, 7, 9, 4, 9, 0, 0, 0, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 0, 7, 6, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 3), (2, 4), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0923_valid : lpqSparseCertificateCheck lpqOrder10Cert0923 = true := by
  decide +kernel

theorem lpqOrder10Cert0923_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0923 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0923_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0923.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0923 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0923 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0923 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0923 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0923 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0923 lpqOrder10Cert0923_semantic_valid) s

theorem lpqOrder10Cert0923_real_primal_bound (x : Fin lpqOrder10Cert0923.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0923 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0923 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0923 lpqOrder10Cert0923_valid x h

def lpqOrder10Cert0924 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2742,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 3, 3, 3, 1, 4, 2, 2, 2, 0, 2, 3, 3, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 1, 6, 1, 8, 9, 9, 9, 1, 0, 1, 1, 7, 8, 2, 9, 9, 9, 0, 2, 2, 2, 6, 9, 9, 3, 9, 9, 1, 2, 1, 3, 6, 9, 9, 9, 4, 9, 1, 2, 1, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 1, 7, 6, 7, 9, 9, 9, 0, 7, 0, 2, 8, 8, 8, 9, 9, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0924_valid : lpqSparseCertificateCheck lpqOrder10Cert0924 = true := by
  decide +kernel

theorem lpqOrder10Cert0924_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0924 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0924_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0924.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0924 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0924 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0924 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0924 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0924 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0924 lpqOrder10Cert0924_semantic_valid) s

theorem lpqOrder10Cert0924_real_primal_bound (x : Fin lpqOrder10Cert0924.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0924 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0924 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0924 lpqOrder10Cert0924_valid x h

def lpqOrder10Cert0925 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2743,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 3, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 3, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 0, 0, 6, 1, 8, 9, 9, 9, 1, 0, 1, 1, 7, 8, 2, 9, 9, 9, 0, 2, 2, 2, 9, 9, 9, 3, 9, 9, 0, 0, 0, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 9, 9, 9, 6, 0, 0, 0, 7, 6, 7, 9, 9, 9, 0, 7, 0, 0, 8, 8, 8, 9, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0925_valid : lpqSparseCertificateCheck lpqOrder10Cert0925 = true := by
  decide +kernel

theorem lpqOrder10Cert0925_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0925 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0925_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0925.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0925 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0925 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0925 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0925 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0925 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0925 lpqOrder10Cert0925_semantic_valid) s

theorem lpqOrder10Cert0925_real_primal_bound (x : Fin lpqOrder10Cert0925.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0925 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0925 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0925 lpqOrder10Cert0925_valid x h

def lpqOrder10Cert0926 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2755,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 1, 2, 4, 0, 4, 4, 6, 3, 1, 3, 5, 2, 2, 4, 0, 2, 4, 3, 3, 1, 3, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 2, 6, 4, 4, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 1, 5, 3, 3, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 7, 8, 8, 9, 1, 0, 1, 1, 7, 6, 2, 8, 8, 9, 0, 2, 0, 1, 8, 8, 7, 3, 8, 9, 0, 0, 3, 1, 8, 8, 7, 8, 4, 9, 0, 0, 4, 1, 6, 9, 7, 8, 8, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 6, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 7, 8, 8, 9, 0, 0, 8, 1, 6, 9, 7, 8, 8, 9, 1, 0, 1, 9],
  demands := [(0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (3, 5), (4, 5), (7, 9)],
  weights := [25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(66, ((49 : ℚ) / (2 : ℚ))), (82, ((1 : ℚ) / (2 : ℚ))), (272, ((49 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0926_valid : lpqSparseCertificateCheck lpqOrder10Cert0926 = true := by
  decide +kernel

theorem lpqOrder10Cert0926_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0926 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0926_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0926.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0926 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0926 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0926 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0926 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0926 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0926 lpqOrder10Cert0926_semantic_valid) s

theorem lpqOrder10Cert0926_real_primal_bound (x : Fin lpqOrder10Cert0926.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0926 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0926 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0926 lpqOrder10Cert0926_valid x h

def lpqOrder10Cert0927 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2756,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 6, 1, 3, 1, 5, 2, 4, 0, 6, 6, 2, 3, 1, 5, 1, 4, 2, 6, 0, 2, 8, 3, 5, 1, 7, 4, 2, 6, 2, 0, 8, 3, 5, 1, 7, 4, 6, 2, 8, 8, 0, 5, 3, 7, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 5, 5, 3, 2, 0, 4, 2, 3, 1, 5, 1, 1, 7, 2, 4, 0, 6, 3, 5, 1, 7, 7, 1, 4, 2, 6, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 2, 6, 1, 7, 8, 8, 9, 1, 0, 1, 2, 7, 6, 2, 8, 8, 9, 0, 2, 1, 2, 6, 8, 7, 3, 8, 9, 1, 0, 3, 2, 6, 8, 7, 8, 4, 9, 1, 0, 4, 2, 7, 6, 9, 8, 8, 5, 0, 2, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 2, 7, 6, 7, 8, 8, 9, 0, 7, 1, 2, 6, 8, 7, 8, 8, 9, 1, 0, 8, 2, 7, 6, 9, 8, 8, 9, 0, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 9), (7, 8), (8, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 81, 81, 25, 25, 49],
  dualCuts := [(173, ((56 : ℚ) / (1 : ℚ))), (338, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0927_valid : lpqSparseCertificateCheck lpqOrder10Cert0927 = true := by
  decide +kernel

theorem lpqOrder10Cert0927_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0927 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0927_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0927.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0927 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0927 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0927 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0927 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0927 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0927 lpqOrder10Cert0927_semantic_valid) s

theorem lpqOrder10Cert0927_real_primal_bound (x : Fin lpqOrder10Cert0927.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0927 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0927 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0927 lpqOrder10Cert0927_valid x h

def lpqOrder10Cert0928 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2757,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 2, 2, 6, 1, 3, 1, 5, 2, 4, 0, 4, 4, 2, 3, 1, 3, 1, 2, 2, 4, 0, 2, 6, 3, 3, 1, 5, 2, 2, 4, 2, 0, 6, 3, 3, 1, 5, 4, 6, 2, 6, 6, 0, 5, 3, 5, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 5, 2, 2, 0, 4, 3, 5, 1, 5, 5, 1, 4, 2, 4, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 2, 6, 1, 7, 8, 8, 9, 1, 0, 1, 2, 7, 6, 2, 8, 8, 9, 0, 2, 0, 2, 8, 8, 7, 3, 8, 9, 0, 0, 3, 2, 8, 8, 7, 8, 4, 9, 0, 0, 4, 2, 7, 6, 9, 8, 8, 5, 0, 2, 0, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 2, 7, 6, 7, 8, 8, 9, 0, 7, 0, 2, 8, 8, 7, 8, 8, 9, 0, 0, 8, 2, 7, 6, 9, 8, 8, 9, 0, 2, 0, 9],
  demands := [(0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (3, 5), (4, 5), (6, 9), (8, 9)],
  weights := [25, 25, 49, 25, 25, 49, 49, 25, 25],
  dualCuts := [(274, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0928_valid : lpqSparseCertificateCheck lpqOrder10Cert0928 = true := by
  decide +kernel

theorem lpqOrder10Cert0928_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0928 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0928_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0928.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0928 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0928 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0928 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0928 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0928 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0928 lpqOrder10Cert0928_semantic_valid) s

theorem lpqOrder10Cert0928_real_primal_bound (x : Fin lpqOrder10Cert0928.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0928 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0928 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0928 lpqOrder10Cert0928_valid x h

def lpqOrder10Cert0929 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2758,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 4, 3, 3, 1, 3, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 4, 4, 4, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 3, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 1, 6, 8, 8, 3, 8, 9, 1, 2, 3, 1, 6, 8, 8, 8, 4, 9, 1, 2, 4, 1, 6, 9, 8, 8, 8, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 1, 7, 6, 7, 8, 8, 9, 0, 7, 2, 1, 6, 8, 8, 8, 8, 9, 1, 2, 8, 1, 6, 9, 8, 8, 8, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 5), (3, 5), (4, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(16, ((25 : ℚ) / (2 : ℚ))), (206, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0929_valid : lpqSparseCertificateCheck lpqOrder10Cert0929 = true := by
  decide +kernel

theorem lpqOrder10Cert0929_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0929 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0929_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0929.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0929 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0929 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0929 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0929 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0929 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0929 lpqOrder10Cert0929_semantic_valid) s

theorem lpqOrder10Cert0929_real_primal_bound (x : Fin lpqOrder10Cert0929.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0929 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0929 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0929 lpqOrder10Cert0929_valid x h

def lpqOrder10Cert0930 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2759,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 4, 3, 3, 1, 3, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 2, 4, 4, 4, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 1, 3, 3, 3, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 1, 6, 1, 8, 8, 8, 9, 1, 0, 1, 1, 7, 8, 2, 8, 8, 9, 0, 2, 2, 1, 8, 8, 8, 3, 8, 9, 0, 0, 3, 1, 8, 8, 8, 8, 4, 9, 0, 0, 4, 1, 6, 9, 8, 8, 8, 5, 1, 0, 1, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 1, 7, 6, 7, 8, 8, 9, 0, 7, 0, 1, 8, 8, 8, 8, 8, 9, 0, 0, 8, 1, 6, 9, 8, 8, 8, 9, 1, 0, 1, 9],
  demands := [(0, 5), (2, 5), (3, 5), (4, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0930_valid : lpqSparseCertificateCheck lpqOrder10Cert0930 = true := by
  decide +kernel

theorem lpqOrder10Cert0930_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0930 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0930_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0930.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0930 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0930 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0930 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0930 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0930 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0930 lpqOrder10Cert0930_semantic_valid) s

theorem lpqOrder10Cert0930_real_primal_bound (x : Fin lpqOrder10Cert0930.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0930 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0930 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0930 lpqOrder10Cert0930_valid x h

def lpqOrder10Cert0931 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2760,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 4, 4, 3, 1, 3, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 2, 3, 5, 1, 3, 4, 2, 4, 2, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 3, 5, 5, 2, 0, 4, 2, 3, 1, 3, 1, 1, 1, 2, 4, 0, 2, 3, 3, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 1, 2, 6, 1, 7, 8, 8, 8, 1, 0, 1, 3, 7, 6, 2, 9, 8, 8, 0, 2, 3, 2, 6, 8, 9, 3, 8, 8, 1, 2, 3, 3, 6, 8, 9, 8, 4, 8, 1, 0, 4, 3, 6, 8, 9, 8, 8, 5, 1, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 1, 2, 7, 6, 7, 9, 8, 8, 0, 7, 1, 2, 6, 8, 9, 8, 8, 8, 1, 0, 8, 3, 7, 8, 9, 9, 8, 8, 0, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 4), (2, 5), (6, 9), (7, 8)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(189, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0931_valid : lpqSparseCertificateCheck lpqOrder10Cert0931 = true := by
  decide +kernel

theorem lpqOrder10Cert0931_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0931 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0931_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0931.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0931 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0931 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0931 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0931 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0931 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0931 lpqOrder10Cert0931_semantic_valid) s

theorem lpqOrder10Cert0931_real_primal_bound (x : Fin lpqOrder10Cert0931.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0931 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0931 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0931 lpqOrder10Cert0931_valid x h

def lpqOrder10Cert0932 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2761,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 9), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 2, 4, 4, 3, 1, 3, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 3, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 1, 1, 3, 3, 4, 2, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 2, 6, 1, 7, 8, 8, 8, 1, 0, 1, 3, 7, 6, 2, 9, 8, 8, 0, 2, 0, 2, 8, 8, 9, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 3, 8, 8, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 2, 7, 6, 7, 8, 8, 8, 0, 7, 0, 2, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 7, 8, 9, 9, 8, 8, 0, 2, 3, 9],
  demands := [(1, 2), (2, 4), (2, 5), (6, 9)],
  weights := [25, 25, 25, 25],
  dualCuts := [(322, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0932_valid : lpqSparseCertificateCheck lpqOrder10Cert0932 = true := by
  decide +kernel

theorem lpqOrder10Cert0932_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0932 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0932_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0932.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0932 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0932 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0932 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0932 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0932 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0932 lpqOrder10Cert0932_semantic_valid) s

theorem lpqOrder10Cert0932_real_primal_bound (x : Fin lpqOrder10Cert0932.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0932 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0932 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0932 lpqOrder10Cert0932_valid x h

def lpqOrder10Cert0933 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2762,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 1, 3, 2, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 3, 1, 3, 1, 3, 3, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 1, 6, 1, 8, 8, 8, 8, 1, 0, 1, 1, 7, 8, 2, 8, 8, 8, 0, 2, 2, 1, 8, 8, 8, 3, 8, 8, 0, 0, 3, 3, 8, 8, 8, 8, 4, 8, 0, 0, 4, 1, 8, 8, 8, 8, 8, 5, 0, 0, 5, 1, 6, 6, 7, 8, 8, 8, 6, 0, 0, 1, 7, 6, 7, 8, 8, 8, 0, 7, 0, 1, 8, 8, 8, 8, 8, 8, 0, 0, 8, 1, 6, 9, 8, 9, 8, 8, 1, 0, 1, 9],
  demands := [(7, 9)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0933_valid : lpqSparseCertificateCheck lpqOrder10Cert0933 = true := by
  decide +kernel

theorem lpqOrder10Cert0933_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0933 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0933_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0933.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0933 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0933 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0933 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0933 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0933 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0933 lpqOrder10Cert0933_semantic_valid) s

theorem lpqOrder10Cert0933_real_primal_bound (x : Fin lpqOrder10Cert0933.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0933 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0933 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0933 lpqOrder10Cert0933_valid x h

def lpqOrder10Cert0934 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2777,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 4, 3, 3, 2, 1, 3, 2, 1, 2, 4, 0, 3, 3, 6, 3, 1, 2, 5, 3, 3, 3, 0, 2, 5, 2, 2, 1, 4, 3, 3, 3, 2, 0, 5, 2, 2, 1, 4, 4, 2, 6, 5, 5, 0, 3, 5, 4, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 3, 1, 2, 2, 5, 2, 0, 1, 4, 2, 2, 2, 1, 1, 4, 1, 1, 0, 3, 3, 1, 5, 4, 4, 1, 2, 4, 3, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 1, 6, 1, 7, 8, 8, 9, 1, 0, 6, 1, 7, 6, 2, 8, 8, 9, 0, 2, 7, 1, 6, 6, 7, 3, 8, 9, 8, 8, 3, 1, 6, 6, 7, 8, 4, 9, 8, 8, 4, 1, 6, 9, 7, 8, 8, 5, 1, 0, 6, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 1, 7, 6, 7, 8, 8, 9, 0, 7, 7, 1, 6, 6, 7, 8, 8, 9, 8, 8, 8, 1, 6, 9, 7, 8, 8, 9, 1, 0, 6, 9],
  demands := [(0, 5), (1, 2), (2, 5), (3, 9), (4, 9), (5, 8), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25],
  dualCuts := [(273, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0934_valid : lpqSparseCertificateCheck lpqOrder10Cert0934 = true := by
  decide +kernel

theorem lpqOrder10Cert0934_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0934 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0934_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0934.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0934 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0934 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0934 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0934 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0934 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0934 lpqOrder10Cert0934_semantic_valid) s

theorem lpqOrder10Cert0934_real_primal_bound (x : Fin lpqOrder10Cert0934.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0934 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0934 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0934 lpqOrder10Cert0934_valid x h

def lpqOrder10Cert0935 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2780,
  edges := [(0, 6), (1, 6), (2, 7), (2, 8), (3, 7), (3, 9), (4, 8), (5, 9), (6, 8), (6, 9)],
  sideColors := [0, 0, 1, 1, 1, 1, 1, 0, 0, 0].map (fun x => x != 0),
  distances := [0, 2, 3, 3, 3, 3, 1, 4, 2, 2, 2, 0, 3, 3, 3, 3, 1, 4, 2, 2, 3, 3, 0, 2, 2, 4, 2, 1, 1, 3, 3, 3, 2, 0, 4, 2, 2, 1, 3, 1, 3, 3, 2, 4, 0, 4, 2, 3, 1, 3, 3, 3, 4, 2, 4, 0, 2, 3, 3, 1, 1, 1, 2, 2, 2, 2, 0, 3, 1, 1, 4, 4, 1, 1, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 1, 3, 1, 2, 0, 2, 2, 2, 3, 1, 3, 1, 1, 2, 2, 0],
  parents := [0, 6, 8, 9, 8, 9, 0, 2, 6, 6, 6, 1, 8, 9, 8, 9, 1, 2, 6, 6, 6, 6, 2, 7, 8, 9, 8, 2, 2, 3, 6, 6, 7, 3, 8, 9, 9, 3, 2, 3, 6, 6, 8, 7, 4, 9, 8, 2, 4, 6, 6, 6, 7, 9, 8, 5, 9, 3, 6, 5, 6, 6, 8, 9, 8, 9, 6, 2, 6, 6, 6, 6, 7, 7, 8, 9, 8, 7, 2, 3, 6, 6, 8, 7, 8, 9, 8, 2, 8, 6, 6, 6, 7, 9, 8, 9, 9, 3, 6, 9],
  demands := [(0, 7), (1, 7), (2, 5), (3, 4), (4, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(202, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0935_valid : lpqSparseCertificateCheck lpqOrder10Cert0935 = true := by
  decide +kernel

theorem lpqOrder10Cert0935_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0935 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0935_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0935.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0935 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0935 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0935 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0935 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0935 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0935 lpqOrder10Cert0935_semantic_valid) s

theorem lpqOrder10Cert0935_real_primal_bound (x : Fin lpqOrder10Cert0935.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0935 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0935 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0935 lpqOrder10Cert0935_valid x h

def lpqOrder10Cert0936 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2783,
  edges := [(0, 6), (0, 7), (1, 6), (1, 9), (2, 7), (3, 8), (4, 8), (5, 9), (6, 8), (7, 8), (8, 9)],
  sideColors := [0, 0, 0, 1, 1, 0, 1, 1, 0, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 3, 3, 4, 1, 1, 2, 3, 2, 0, 4, 3, 3, 2, 1, 3, 2, 1, 2, 4, 0, 3, 3, 4, 3, 1, 2, 3, 3, 3, 3, 0, 2, 3, 2, 2, 1, 2, 3, 3, 3, 2, 0, 3, 2, 2, 1, 2, 4, 2, 4, 3, 3, 0, 3, 3, 2, 1, 1, 1, 3, 2, 2, 3, 0, 2, 1, 2, 1, 3, 1, 2, 2, 3, 2, 0, 1, 2, 2, 2, 2, 1, 1, 2, 1, 1, 0, 1, 3, 1, 3, 2, 2, 1, 2, 2, 1, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 6, 1, 6, 1, 7, 8, 8, 9, 1, 0, 6, 1, 7, 6, 2, 8, 8, 9, 0, 2, 7, 8, 6, 6, 7, 3, 8, 9, 8, 8, 3, 8, 6, 6, 7, 8, 4, 9, 8, 8, 4, 8, 6, 9, 7, 8, 8, 5, 1, 8, 9, 5, 6, 6, 7, 8, 8, 9, 6, 0, 6, 1, 7, 6, 7, 8, 8, 9, 0, 7, 7, 8, 6, 6, 7, 8, 8, 9, 8, 8, 8, 8, 6, 9, 7, 8, 8, 9, 1, 8, 9, 9],
  demands := [(0, 5), (1, 2), (2, 5)],
  weights := [25, 25, 25],
  dualCuts := [(273, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0936_valid : lpqSparseCertificateCheck lpqOrder10Cert0936 = true := by
  decide +kernel

theorem lpqOrder10Cert0936_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0936 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0936_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0936.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0936 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0936 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0936 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0936 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0936 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0936 lpqOrder10Cert0936_semantic_valid) s

theorem lpqOrder10Cert0936_real_primal_bound (x : Fin lpqOrder10Cert0936.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0936 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0936 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0936 lpqOrder10Cert0936_valid x h

def lpqOrder10Cert0937 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2791,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 4, 4, 0, 2, 3, 3, 3, 1, 2, 2, 4, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 0, 6, 8, 8, 3, 9, 9, 1, 2, 3, 1, 9, 9, 7, 8, 4, 9, 0, 0, 1, 4, 9, 9, 7, 8, 9, 5, 0, 0, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 0, 7, 6, 7, 8, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 9, 9, 7, 8, 9, 9, 0, 0, 1, 9],
  demands := [(0, 3), (2, 4), (2, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(134, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0937_valid : lpqSparseCertificateCheck lpqOrder10Cert0937 = true := by
  decide +kernel

theorem lpqOrder10Cert0937_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0937 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0937_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0937.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0937 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0937 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0937 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0937 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0937 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0937 lpqOrder10Cert0937_semantic_valid) s

theorem lpqOrder10Cert0937_real_primal_bound (x : Fin lpqOrder10Cert0937.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0937 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0937 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0937 lpqOrder10Cert0937_valid x h

def lpqOrder10Cert0938 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2792,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 2, 4, 0, 2, 3, 3, 3, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 2, 6, 8, 8, 3, 9, 9, 1, 2, 3, 1, 6, 9, 9, 8, 4, 9, 1, 2, 1, 4, 6, 9, 9, 8, 9, 5, 1, 2, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 1, 7, 6, 7, 8, 9, 9, 0, 7, 2, 2, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 6, 9, 9, 8, 9, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (2 : ℚ))), (24, ((25 : ℚ) / (2 : ℚ))), (415, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((125 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0938_valid : lpqSparseCertificateCheck lpqOrder10Cert0938 = true := by
  decide +kernel

theorem lpqOrder10Cert0938_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0938 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0938_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0938.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0938 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0938 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0938 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0938 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0938 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0938 lpqOrder10Cert0938_semantic_valid) s

theorem lpqOrder10Cert0938_real_primal_bound (x : Fin lpqOrder10Cert0938.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0938 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0938 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0938 lpqOrder10Cert0938_valid x h

def lpqOrder10Cert0939 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2793,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 2, 6, 8, 8, 3, 9, 9, 1, 2, 3, 1, 9, 9, 9, 8, 4, 9, 0, 0, 1, 4, 9, 9, 9, 8, 9, 5, 0, 0, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 0, 7, 6, 7, 8, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 9, 9, 9, 8, 9, 9, 0, 0, 1, 9],
  demands := [(0, 3), (3, 4), (3, 5)],
  weights := [25, 25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0939_valid : lpqSparseCertificateCheck lpqOrder10Cert0939 = true := by
  decide +kernel

theorem lpqOrder10Cert0939_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0939 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0939_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0939.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0939 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0939 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0939 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0939 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0939 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0939 lpqOrder10Cert0939_semantic_valid) s

theorem lpqOrder10Cert0939_real_primal_bound (x : Fin lpqOrder10Cert0939.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0939 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0939 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0939 lpqOrder10Cert0939_valid x h

def lpqOrder10Cert0940 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2794,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 4, 4, 1, 3, 1, 3, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 3, 1, 2, 4, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 3, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 0, 7, 8, 2, 8, 9, 9, 0, 2, 2, 0, 9, 8, 8, 3, 9, 9, 1, 2, 3, 3, 9, 6, 7, 9, 4, 9, 0, 0, 3, 4, 9, 6, 7, 9, 9, 5, 0, 0, 3, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 3, 9, 6, 7, 9, 9, 9, 0, 0, 3, 9],
  demands := [(1, 4), (1, 5), (2, 4), (2, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(8, ((25 : ℚ) / (1 : ℚ))), (16, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0940_valid : lpqSparseCertificateCheck lpqOrder10Cert0940 = true := by
  decide +kernel

theorem lpqOrder10Cert0940_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0940 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0940_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0940.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0940 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0940 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0940 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0940 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0940 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0940 lpqOrder10Cert0940_semantic_valid) s

theorem lpqOrder10Cert0940_real_primal_bound (x : Fin lpqOrder10Cert0940.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0940 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0940 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0940 lpqOrder10Cert0940_valid x h

def lpqOrder10Cert0941 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2795,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 4, 2, 0, 2, 3, 5, 3, 1, 4, 2, 4, 2, 2, 0, 3, 5, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 5, 5, 2, 0, 2, 4, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 3, 1, 1, 1, 2, 4, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 1, 6, 8, 8, 3, 9, 9, 1, 2, 3, 3, 6, 9, 8, 9, 4, 9, 1, 0, 1, 4, 6, 9, 8, 9, 9, 5, 1, 0, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 1, 7, 6, 7, 8, 9, 9, 0, 7, 2, 1, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 6, 9, 8, 9, 9, 9, 1, 0, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5), (2, 4), (2, 5), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(284, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0941_valid : lpqSparseCertificateCheck lpqOrder10Cert0941 = true := by
  decide +kernel

theorem lpqOrder10Cert0941_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0941 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0941_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0941.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0941 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0941 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0941 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0941 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0941 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0941 lpqOrder10Cert0941_semantic_valid) s

theorem lpqOrder10Cert0941_real_primal_bound (x : Fin lpqOrder10Cert0941.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0941 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0941 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0941 lpqOrder10Cert0941_valid x h

def lpqOrder10Cert0942 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2796,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 0, 9, 8, 8, 3, 9, 9, 1, 2, 3, 3, 9, 9, 7, 9, 4, 9, 0, 0, 1, 4, 9, 9, 7, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 9, 9, 7, 9, 9, 9, 0, 0, 1, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0942_valid : lpqSparseCertificateCheck lpqOrder10Cert0942 = true := by
  decide +kernel

theorem lpqOrder10Cert0942_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0942 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0942_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0942.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0942 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0942 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0942 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0942 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0942 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0942 lpqOrder10Cert0942_semantic_valid) s

theorem lpqOrder10Cert0942_real_primal_bound (x : Fin lpqOrder10Cert0942.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0942 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0942 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0942 lpqOrder10Cert0942_valid x h

def lpqOrder10Cert0943 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2797,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 2, 6, 8, 8, 3, 9, 9, 1, 2, 3, 3, 6, 9, 9, 9, 4, 9, 1, 2, 1, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 1, 7, 6, 7, 8, 9, 9, 0, 7, 2, 2, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 3), (0, 4), (0, 5)],
  weights := [25, 25, 25],
  dualCuts := [(511, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0943_valid : lpqSparseCertificateCheck lpqOrder10Cert0943 = true := by
  decide +kernel

theorem lpqOrder10Cert0943_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0943 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0943_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0943.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0943 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0943 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0943 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0943 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0943 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0943 lpqOrder10Cert0943_semantic_valid) s

theorem lpqOrder10Cert0943_real_primal_bound (x : Fin lpqOrder10Cert0943.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0943 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0943 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0943 lpqOrder10Cert0943_valid x h

def lpqOrder10Cert0944 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2798,
  edges := [(0, 6), (0, 7), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 3, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 3, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 9, 9, 9, 0, 0, 1, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 2, 9, 8, 8, 3, 9, 9, 1, 2, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 1, 4, 9, 9, 9, 9, 9, 5, 0, 0, 1, 5, 6, 6, 7, 9, 9, 9, 6, 0, 1, 0, 7, 6, 7, 9, 9, 9, 0, 7, 2, 0, 6, 8, 8, 8, 9, 9, 1, 2, 8, 1, 9, 9, 9, 9, 9, 9, 0, 0, 1, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0944_valid : lpqSparseCertificateCheck lpqOrder10Cert0944 = true := by
  decide +kernel

theorem lpqOrder10Cert0944_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0944 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0944_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0944.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0944 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0944 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0944 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0944 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0944 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0944 lpqOrder10Cert0944_semantic_valid) s

theorem lpqOrder10Cert0944_real_primal_bound (x : Fin lpqOrder10Cert0944.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0944 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0944 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0944 lpqOrder10Cert0944_valid x h

def lpqOrder10Cert0945 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2806,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 5, 5, 3, 3, 1, 4, 3, 3, 3, 5, 0, 2, 2, 2, 4, 1, 3, 3, 3, 5, 2, 0, 2, 2, 4, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 4, 4, 2, 2, 0, 3, 2, 2, 2, 4, 1, 1, 1, 1, 3, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 8, 9, 9, 0, 2, 2, 7, 6, 8, 8, 3, 9, 9, 1, 2, 3, 6, 6, 6, 7, 8, 4, 9, 9, 9, 1, 4, 6, 6, 7, 8, 9, 5, 9, 9, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 6, 7, 6, 7, 8, 9, 9, 0, 7, 2, 7, 6, 8, 8, 8, 9, 9, 1, 2, 8, 6, 6, 6, 7, 8, 9, 9, 9, 9, 1, 9],
  demands := [(0, 3), (3, 9), (4, 8), (5, 8)],
  weights := [25, 25, 25, 25],
  dualCuts := [(132, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0945_valid : lpqSparseCertificateCheck lpqOrder10Cert0945 = true := by
  decide +kernel

theorem lpqOrder10Cert0945_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0945 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0945_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0945.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0945 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0945 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0945 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0945 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0945 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0945 lpqOrder10Cert0945_semantic_valid) s

theorem lpqOrder10Cert0945_real_primal_bound (x : Fin lpqOrder10Cert0945.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0945 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0945 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0945 lpqOrder10Cert0945_valid x h

def lpqOrder10Cert0946 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2808,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)],
  sideColors := [0, 0, 0, 0, 1, 1, 1, 1, 1, 0].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 3, 3, 1, 1, 3, 2, 2, 0, 2, 2, 3, 3, 1, 3, 1, 2, 2, 2, 0, 2, 3, 3, 3, 1, 1, 2, 4, 2, 2, 0, 3, 3, 3, 3, 1, 2, 3, 3, 3, 3, 0, 2, 2, 2, 2, 1, 3, 3, 3, 3, 2, 0, 2, 2, 2, 1, 1, 1, 3, 3, 2, 2, 0, 2, 2, 1, 1, 3, 1, 3, 2, 2, 2, 0, 2, 1, 3, 1, 1, 1, 2, 2, 2, 2, 0, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 1, 6, 6, 1, 8, 8, 9, 9, 1, 0, 1, 6, 7, 8, 2, 8, 9, 9, 0, 2, 2, 7, 6, 8, 8, 3, 9, 9, 1, 2, 3, 8, 6, 6, 7, 8, 4, 9, 9, 9, 9, 4, 6, 6, 7, 8, 9, 5, 9, 9, 9, 5, 6, 6, 7, 8, 9, 9, 6, 0, 1, 6, 7, 6, 7, 8, 9, 9, 0, 7, 2, 7, 6, 8, 8, 8, 9, 9, 1, 2, 8, 8, 6, 6, 7, 8, 9, 9, 9, 9, 9, 9],
  demands := [(0, 3)],
  weights := [25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0946_valid : lpqSparseCertificateCheck lpqOrder10Cert0946 = true := by
  decide +kernel

theorem lpqOrder10Cert0946_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0946 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0946_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0946.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0946 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0946 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0946 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0946 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0946 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0946 lpqOrder10Cert0946_semantic_valid) s

theorem lpqOrder10Cert0946_real_primal_bound (x : Fin lpqOrder10Cert0946.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0946 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0946 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0946 lpqOrder10Cert0946_valid x h

def lpqOrder10Cert0947 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2811,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 4, 2, 2, 4, 0, 2, 3, 3, 3, 1, 4, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 1, 6, 9, 9, 8, 4, 9, 1, 2, 1, 4, 6, 9, 9, 8, 9, 5, 1, 2, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 1, 7, 6, 7, 8, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 6, 9, 9, 8, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5), (3, 4), (3, 5)],
  weights := [25, 25, 25, 25],
  dualCuts := [(24, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0947_valid : lpqSparseCertificateCheck lpqOrder10Cert0947 = true := by
  decide +kernel

theorem lpqOrder10Cert0947_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0947 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0947_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0947.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0947 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0947 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0947 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0947 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0947 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0947 lpqOrder10Cert0947_semantic_valid) s

theorem lpqOrder10Cert0947_real_primal_bound (x : Fin lpqOrder10Cert0947.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0947 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0947 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0947 lpqOrder10Cert0947_valid x h

def lpqOrder10Cert0948 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2812,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 4, 4, 3, 3, 1, 3, 2, 2, 2, 4, 0, 2, 3, 3, 3, 1, 2, 2, 2, 4, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 3, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 0, 9, 9, 9, 8, 4, 9, 0, 0, 0, 4, 9, 9, 9, 8, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 6, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 8, 9, 9, 0, 0, 0, 9],
  demands := [(3, 4), (3, 5)],
  weights := [25, 25],
  dualCuts := [(4, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0948_valid : lpqSparseCertificateCheck lpqOrder10Cert0948 = true := by
  decide +kernel

theorem lpqOrder10Cert0948_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0948 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0948_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0948.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0948 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0948 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0948 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0948 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0948 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0948 lpqOrder10Cert0948_semantic_valid) s

theorem lpqOrder10Cert0948_real_primal_bound (x : Fin lpqOrder10Cert0948.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0948 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0948 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0948 lpqOrder10Cert0948_valid x h

def lpqOrder10Cert0949 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2813,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 4, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 3, 1, 2, 2, 4, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 3, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 0, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 9, 7, 9, 4, 9, 0, 0, 0, 4, 9, 9, 7, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 6, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 7, 9, 9, 9, 0, 0, 0, 9],
  demands := [(2, 4), (2, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0949_valid : lpqSparseCertificateCheck lpqOrder10Cert0949 = true := by
  decide +kernel

theorem lpqOrder10Cert0949_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0949 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0949_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0949.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0949 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0949 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0949 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0949 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0949 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0949 lpqOrder10Cert0949_semantic_valid) s

theorem lpqOrder10Cert0949_real_primal_bound (x : Fin lpqOrder10Cert0949.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0949 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0949 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0949 lpqOrder10Cert0949_valid x h

def lpqOrder10Cert0950 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2814,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 4, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 3, 1, 4, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 3, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 1, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 6, 9, 9, 9, 4, 9, 1, 2, 1, 4, 6, 9, 9, 9, 9, 5, 1, 2, 1, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 1, 7, 6, 7, 8, 9, 9, 0, 7, 0, 2, 8, 8, 8, 8, 9, 9, 0, 0, 8, 1, 6, 9, 9, 9, 9, 9, 1, 2, 1, 9],
  demands := [(0, 4), (0, 5)],
  weights := [25, 25],
  dualCuts := [],
  dualUpper := [(0, ((25 : ℚ) / (1 : ℚ))), (1, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0950_valid : lpqSparseCertificateCheck lpqOrder10Cert0950 = true := by
  decide +kernel

theorem lpqOrder10Cert0950_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0950 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0950_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0950.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0950 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0950 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0950 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0950 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0950 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0950 lpqOrder10Cert0950_semantic_valid) s

theorem lpqOrder10Cert0950_real_primal_bound (x : Fin lpqOrder10Cert0950.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0950 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0950 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0950 lpqOrder10Cert0950_valid x h

def lpqOrder10Cert0951 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2815,
  edges := [(0, 6), (0, 7), (0, 8), (0, 9), (1, 6), (1, 8), (1, 9), (2, 7), (2, 8), (2, 9), (3, 8), (3, 9), (4, 9), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 1, 2, 0, 2, 2, 2, 2, 1, 3, 1, 1, 2, 2, 0, 2, 2, 2, 3, 1, 1, 1, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 2, 3, 3, 3, 1, 2, 2, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 3, 3, 3, 3, 0, 2, 2, 2, 1, 3, 1, 3, 3, 3, 2, 0, 2, 2, 1, 1, 1, 1, 3, 3, 2, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0],
  parents := [0, 6, 7, 8, 9, 9, 0, 0, 0, 0, 6, 1, 8, 8, 9, 9, 1, 0, 1, 1, 7, 8, 2, 8, 9, 9, 0, 2, 2, 2, 8, 8, 8, 3, 9, 9, 0, 0, 3, 3, 9, 9, 9, 9, 4, 9, 0, 0, 0, 4, 9, 9, 9, 9, 9, 5, 0, 0, 0, 5, 6, 6, 7, 8, 9, 9, 6, 0, 0, 0, 7, 6, 7, 8, 9, 9, 0, 7, 0, 0, 8, 8, 8, 8, 9, 9, 0, 0, 8, 0, 9, 9, 9, 9, 9, 9, 0, 0, 0, 9],
  demands := [],
  weights := [],
  dualCuts := [],
  dualUpper := [],
  recordedValue := ((0 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0951_valid : lpqSparseCertificateCheck lpqOrder10Cert0951 = true := by
  decide +kernel

theorem lpqOrder10Cert0951_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0951 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0951_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0951.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0951 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0951 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0951 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0951 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0951 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0951 lpqOrder10Cert0951_semantic_valid) s

theorem lpqOrder10Cert0951_real_primal_bound (x : Fin lpqOrder10Cert0951.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0951 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0951 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0951 lpqOrder10Cert0951_valid x h

def lpqOrder10Cert0952 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2828,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 6, 1, 1, 3, 5, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 6, 6, 8, 3, 1, 5, 7, 4, 2, 6, 0, 2, 2, 3, 5, 1, 1, 4, 2, 6, 2, 0, 4, 3, 5, 1, 3, 6, 4, 8, 2, 4, 0, 5, 7, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 5, 5, 7, 2, 0, 4, 6, 3, 1, 5, 1, 1, 3, 2, 4, 0, 2, 5, 3, 7, 1, 3, 1, 4, 6, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 3, 6, 1, 7, 8, 8, 9, 1, 0, 1, 3, 7, 6, 2, 8, 8, 9, 0, 2, 1, 3, 6, 8, 7, 3, 8, 9, 1, 0, 3, 3, 6, 8, 7, 8, 4, 9, 1, 0, 4, 3, 6, 8, 7, 9, 8, 5, 1, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 3, 7, 6, 7, 8, 8, 9, 0, 7, 1, 3, 6, 8, 7, 8, 8, 9, 1, 0, 8, 3, 6, 8, 7, 9, 8, 9, 1, 0, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5), (6, 9), (7, 8), (7, 9)],
  weights := [25, 25, 49, 25, 25, 49, 49, 81, 25, 25, 25, 49],
  dualCuts := [(2, ((25 : ℚ) / (1 : ℚ))), (16, ((7 : ℚ) / (1 : ℚ))), (272, ((18 : ℚ) / (1 : ℚ))), (412, ((31 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((81 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0952_valid : lpqSparseCertificateCheck lpqOrder10Cert0952 = true := by
  decide +kernel

theorem lpqOrder10Cert0952_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0952 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0952_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0952.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0952 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0952 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0952 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0952 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0952 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0952 lpqOrder10Cert0952_semantic_valid) s

theorem lpqOrder10Cert0952_real_primal_bound (x : Fin lpqOrder10Cert0952.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0952 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0952 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0952 lpqOrder10Cert0952_valid x h

def lpqOrder10Cert0953 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2829,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 4, 2, 2, 4, 1, 3, 1, 3, 2, 4, 0, 4, 4, 6, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 4, 3, 3, 1, 3, 4, 4, 6, 2, 4, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 3, 1, 1, 3, 2, 2, 0, 2, 3, 3, 5, 1, 3, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 7, 8, 8, 9, 1, 0, 1, 3, 7, 6, 2, 8, 8, 9, 0, 2, 0, 3, 8, 8, 7, 3, 8, 9, 0, 0, 3, 3, 8, 8, 7, 8, 4, 9, 0, 0, 4, 3, 8, 8, 7, 9, 8, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 6, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 7, 8, 8, 9, 0, 0, 8, 3, 8, 8, 7, 9, 8, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 2), (1, 5), (2, 3), (2, 4), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 49, 25, 25, 25],
  dualCuts := [(66, ((49 : ℚ) / (2 : ℚ))), (272, ((49 : ℚ) / (2 : ℚ))), (274, ((1 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0953_valid : lpqSparseCertificateCheck lpqOrder10Cert0953 = true := by
  decide +kernel

theorem lpqOrder10Cert0953_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0953 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0953_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0953.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0953 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0953 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0953 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0953 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0953 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0953 lpqOrder10Cert0953_semantic_valid) s

theorem lpqOrder10Cert0953_real_primal_bound (x : Fin lpqOrder10Cert0953.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0953 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0953 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0953 lpqOrder10Cert0953_valid x h

def lpqOrder10Cert0954 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2830,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 6, 1, 1, 3, 5, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 4, 3, 3, 1, 3, 6, 4, 4, 2, 4, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 3, 1, 1, 1, 1, 3, 2, 2, 0, 2, 5, 3, 3, 1, 3, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 1, 3, 6, 1, 8, 8, 8, 9, 1, 0, 1, 3, 7, 8, 2, 8, 8, 9, 0, 2, 2, 3, 6, 8, 8, 3, 8, 9, 1, 2, 3, 3, 6, 8, 8, 8, 4, 9, 1, 2, 4, 3, 6, 8, 8, 9, 8, 5, 1, 2, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 1, 3, 7, 6, 7, 8, 8, 9, 0, 7, 2, 3, 6, 8, 8, 8, 8, 9, 1, 2, 8, 3, 6, 8, 8, 9, 8, 9, 1, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 5), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 49, 25, 25, 25, 25, 25],
  dualCuts := [(276, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(1, ((25 : ℚ) / (1 : ℚ))), (2, ((24 : ℚ) / (1 : ℚ)))],
  recordedValue := ((74 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0954_valid : lpqSparseCertificateCheck lpqOrder10Cert0954 = true := by
  decide +kernel

theorem lpqOrder10Cert0954_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0954 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0954_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0954.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0954 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0954 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0954 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0954 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0954 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0954 lpqOrder10Cert0954_semantic_valid) s

theorem lpqOrder10Cert0954_real_primal_bound (x : Fin lpqOrder10Cert0954.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0954 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0954 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0954 lpqOrder10Cert0954_valid x h

def lpqOrder10Cert0955 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2831,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (5, 9)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 4, 1, 1, 1, 3, 2, 0, 2, 2, 2, 4, 1, 3, 1, 3, 2, 2, 0, 2, 2, 4, 3, 1, 1, 3, 2, 2, 2, 0, 2, 2, 3, 3, 1, 1, 2, 2, 2, 2, 0, 4, 3, 3, 1, 3, 4, 4, 4, 2, 4, 0, 5, 5, 3, 1, 1, 1, 3, 3, 3, 5, 0, 2, 2, 4, 1, 3, 1, 3, 3, 5, 2, 0, 2, 4, 1, 1, 1, 1, 1, 3, 2, 2, 0, 2, 3, 3, 3, 1, 3, 1, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 9, 0, 0, 0, 3, 6, 1, 8, 8, 8, 9, 1, 0, 1, 3, 7, 8, 2, 8, 8, 9, 0, 2, 2, 3, 8, 8, 8, 3, 8, 9, 0, 0, 3, 3, 8, 8, 8, 8, 4, 9, 0, 0, 4, 3, 8, 8, 8, 9, 8, 5, 0, 0, 3, 5, 6, 6, 7, 8, 8, 9, 6, 0, 0, 3, 7, 6, 7, 8, 8, 9, 0, 7, 0, 3, 8, 8, 8, 8, 8, 9, 0, 0, 8, 3, 8, 8, 8, 9, 8, 9, 0, 0, 3, 9],
  demands := [(0, 5), (1, 5), (2, 5), (4, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(272, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((25 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0955_valid : lpqSparseCertificateCheck lpqOrder10Cert0955 = true := by
  decide +kernel

theorem lpqOrder10Cert0955_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0955 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0955_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0955.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0955 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0955 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0955 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0955 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0955 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0955 lpqOrder10Cert0955_semantic_valid) s

theorem lpqOrder10Cert0955_real_primal_bound (x : Fin lpqOrder10Cert0955.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0955 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0955 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0955 lpqOrder10Cert0955_valid x h

def lpqOrder10Cert0956 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2833,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 4, 4, 4, 1, 3, 3, 5, 2, 4, 0, 4, 4, 4, 3, 1, 3, 5, 2, 4, 4, 0, 2, 2, 3, 3, 1, 1, 2, 4, 4, 2, 0, 2, 3, 3, 1, 1, 2, 4, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 2, 4, 1, 3, 3, 1, 1, 1, 2, 2, 0, 2, 3, 5, 5, 1, 1, 3, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 0, 0, 3, 7, 6, 2, 8, 8, 8, 0, 2, 0, 3, 8, 6, 7, 3, 8, 8, 0, 0, 3, 3, 8, 6, 7, 8, 4, 8, 0, 0, 4, 4, 8, 6, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 6, 7, 8, 8, 8, 0, 7, 0, 3, 8, 6, 7, 8, 8, 8, 0, 0, 8, 3, 8, 6, 7, 9, 9, 8, 0, 0, 3, 9],
  demands := [(1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25, 25, 25, 25],
  dualCuts := [(33, ((25 : ℚ) / (2 : ℚ))), (66, ((25 : ℚ) / (2 : ℚ))), (412, ((25 : ℚ) / (2 : ℚ)))],
  dualUpper := [],
  recordedValue := ((75 : ℚ) / (2 : ℚ))
}
theorem lpqOrder10Cert0956_valid : lpqSparseCertificateCheck lpqOrder10Cert0956 = true := by
  decide +kernel

theorem lpqOrder10Cert0956_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0956 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0956_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0956.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0956 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0956 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0956 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0956 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0956 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0956 lpqOrder10Cert0956_semantic_valid) s

theorem lpqOrder10Cert0956_real_primal_bound (x : Fin lpqOrder10Cert0956.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0956 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0956 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0956 lpqOrder10Cert0956_valid x h

def lpqOrder10Cert0957 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2834,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 5, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 6, 6, 6, 3, 1, 5, 7, 4, 2, 6, 0, 2, 2, 3, 5, 1, 1, 4, 2, 6, 2, 0, 2, 3, 5, 1, 1, 4, 2, 6, 2, 2, 0, 3, 5, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 5, 5, 5, 2, 0, 4, 6, 3, 1, 5, 1, 1, 1, 2, 4, 0, 2, 5, 3, 7, 1, 1, 3, 4, 6, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 1, 3, 6, 1, 7, 8, 8, 8, 1, 0, 1, 3, 7, 6, 2, 8, 8, 8, 0, 2, 1, 3, 6, 8, 7, 3, 8, 8, 1, 0, 3, 3, 6, 8, 7, 8, 4, 8, 1, 0, 4, 4, 6, 8, 7, 8, 8, 5, 1, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 1, 3, 7, 6, 7, 8, 8, 8, 0, 7, 1, 3, 6, 8, 7, 8, 8, 8, 1, 0, 8, 3, 6, 8, 7, 9, 9, 8, 1, 0, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (2, 4), (2, 5), (6, 9), (7, 8), (7, 9)],
  weights := [25, 25, 25, 25, 49, 49, 49, 25, 25, 49],
  dualCuts := [(413, ((49 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((49 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0957_valid : lpqSparseCertificateCheck lpqOrder10Cert0957 = true := by
  decide +kernel

theorem lpqOrder10Cert0957_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0957 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0957_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0957.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0957 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0957 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0957 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0957 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0957 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0957 lpqOrder10Cert0957_semantic_valid) s

theorem lpqOrder10Cert0957_real_primal_bound (x : Fin lpqOrder10Cert0957.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0957 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0957 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0957 lpqOrder10Cert0957_valid x h

def lpqOrder10Cert0958 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2835,
  edges := [(0, 6), (0, 7), (0, 8), (1, 6), (1, 8), (2, 7), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 2, 2, 2, 1, 1, 1, 3, 2, 0, 4, 2, 2, 2, 1, 3, 1, 3, 2, 4, 0, 4, 4, 4, 3, 1, 3, 5, 2, 2, 4, 0, 2, 2, 3, 3, 1, 1, 2, 2, 4, 2, 0, 2, 3, 3, 1, 1, 2, 2, 4, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 2, 4, 1, 1, 3, 1, 1, 1, 2, 2, 0, 2, 3, 3, 5, 1, 1, 3, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 0, 3, 6, 1, 7, 8, 8, 8, 1, 0, 1, 3, 7, 6, 2, 8, 8, 8, 0, 2, 0, 3, 8, 8, 7, 3, 8, 8, 0, 0, 3, 3, 8, 8, 7, 8, 4, 8, 0, 0, 4, 4, 8, 8, 7, 8, 8, 5, 0, 0, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 0, 3, 7, 6, 7, 8, 8, 8, 0, 7, 0, 3, 8, 8, 7, 8, 8, 8, 0, 0, 8, 3, 8, 8, 7, 9, 9, 8, 0, 0, 3, 9],
  demands := [(1, 2), (2, 3), (2, 4), (2, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25, 25],
  dualCuts := [(66, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [(4, ((25 : ℚ) / (1 : ℚ)))],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0958_valid : lpqSparseCertificateCheck lpqOrder10Cert0958 = true := by
  decide +kernel

theorem lpqOrder10Cert0958_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0958 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0958_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0958.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0958 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0958 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0958 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0958 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0958 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0958 lpqOrder10Cert0958_semantic_valid) s

theorem lpqOrder10Cert0958_real_primal_bound (x : Fin lpqOrder10Cert0958.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0958 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0958 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0958 lpqOrder10Cert0958_valid x h

def lpqOrder10Cert0959 : LPQSparseCertificate := {
  vertexCount := 10,
  sourceIndex := 2836,
  edges := [(0, 6), (0, 7), (1, 6), (1, 8), (2, 7), (2, 8), (3, 8), (3, 9), (4, 8), (4, 9), (5, 8)],
  sideColors := [0, 0, 0, 0, 0, 0, 1, 1, 1, 1].map (fun x => x != 0),
  distances := [0, 2, 2, 4, 4, 4, 1, 1, 3, 5, 2, 0, 2, 2, 2, 2, 1, 3, 1, 3, 2, 2, 0, 2, 2, 2, 3, 1, 1, 3, 4, 2, 2, 0, 2, 2, 3, 3, 1, 1, 4, 2, 2, 2, 0, 2, 3, 3, 1, 1, 4, 2, 2, 2, 2, 0, 3, 3, 1, 3, 1, 1, 3, 3, 3, 3, 0, 2, 2, 4, 1, 3, 1, 3, 3, 3, 2, 0, 2, 4, 3, 1, 1, 1, 1, 1, 2, 2, 0, 2, 5, 3, 3, 1, 1, 3, 4, 4, 2, 0],
  parents := [0, 6, 7, 8, 8, 8, 0, 0, 1, 3, 6, 1, 8, 8, 8, 8, 1, 0, 1, 3, 7, 8, 2, 8, 8, 8, 0, 2, 2, 3, 6, 8, 8, 3, 8, 8, 1, 2, 3, 3, 6, 8, 8, 8, 4, 8, 1, 2, 4, 4, 6, 8, 8, 8, 8, 5, 1, 2, 5, 3, 6, 6, 7, 8, 8, 8, 6, 0, 1, 3, 7, 6, 7, 8, 8, 8, 0, 7, 2, 3, 6, 8, 8, 8, 8, 8, 1, 2, 8, 3, 6, 8, 8, 9, 9, 8, 1, 2, 3, 9],
  demands := [(0, 3), (0, 4), (0, 5), (6, 9), (7, 9)],
  weights := [25, 25, 25, 25, 25],
  dualCuts := [(412, ((25 : ℚ) / (1 : ℚ)))],
  dualUpper := [],
  recordedValue := ((50 : ℚ) / (1 : ℚ))
}
theorem lpqOrder10Cert0959_valid : lpqSparseCertificateCheck lpqOrder10Cert0959 = true := by
  decide +kernel

theorem lpqOrder10Cert0959_semantic_valid : lpqSparseGraphSemanticCheck lpqOrder10Cert0959 = true := by
  classical
  decide +kernel

theorem lpqOrder10Cert0959_distances_are_shortest :
    ∀ s : Fin lpqOrder10Cert0959.vertexCount, ∀ t,
      (∀ k, LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0959 u.val v.val) s k t →
        lpqSparseDistanceAt lpqOrder10Cert0959 s.val t.val ≤ k) ∧
      LPQSparseWalk (fun u v => lpqSparseAdjacent lpqOrder10Cert0959 u.val v.val) s
        (lpqSparseDistanceAt lpqOrder10Cert0959 s.val t.val) t := by
  intro s
  exact lpqSparseSemanticDistances_are_shortest lpqOrder10Cert0959 (lpqSparseGraphSemanticCheck_sound lpqOrder10Cert0959 lpqOrder10Cert0959_semantic_valid) s

theorem lpqOrder10Cert0959_real_primal_bound (x : Fin lpqOrder10Cert0959.demands.length → ℝ)
    (h : lpqSparseLPQFeasible lpqOrder10Cert0959 x) :
    lpqSparsePrimalObjective lpqOrder10Cert0959 x ≤ (10 : ℝ) ^ 2 := by
  exact lpq_sparse_certificate_bounds_lp_feasible lpqOrder10Cert0959 lpqOrder10Cert0959_valid x h

end Erdos23
